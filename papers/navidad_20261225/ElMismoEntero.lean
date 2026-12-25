import Std

/-!
Vicuñas y Leonas. Apéndice lógico de «El mismo entero».
Sólo Std. Los relojes cuentan pasos del atajo T, también después de 1.
Las pruebas son sobre todos los naturales del dominio indicado.
Un test es un predicado. Su computabilidad se verifica por separado en el texto.
-/
namespace Vicunas.Navidad

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x + 1) / 2

def iterar : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => T (iterar i x)

theorem sumar (i j x : Nat) : iterar (i+j) x = iterar j (iterar i x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, iterar, ih, iterar]

theorem positivo {x : Nat} (hx : 0 < x) (j : Nat) : 0 < iterar j x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [iterar]
    unfold T
    split <;> omega

theorem ciclo (i : Nat) : iterar i 1 = 1 ∨ iterar i 1 = 2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [iterar]
    rcases ih with h|h <;> rw [h] <;> decide

def Llega (x : Nat) : Prop := ∃ j, iterar j x = 1
def Menor (x : Nat) : Prop :=
  ∃ y, 0 < y ∧ y < x ∧ ∃ i j, iterar i x = iterar j y

theorem transfiere {x y i j k : Nat}
    (h : iterar i x = iterar j y) (e : iterar k y = 1) :
    ∃ t ≤ i + k + 1, iterar t x = 1 := by
  have u : iterar (i+k) x = iterar j 1 := by
    rw [sumar, h, ← sumar, Nat.add_comm j k, sumar k, e]
  rcases ciclo j with p|p
  · exact ⟨i+k, by omega, u.trans p⟩
  · exact ⟨i+k+1, Nat.le_refl _, by rw [iterar, u, p]; rfl⟩

/-- s es el presupuesto, x el origen. Sólo se evalúa para x ≥ 2. -/
abbrev Test := Nat → Nat → Prop
def Prefijo (P : Nat → Prop) (n : Nat) : Prop := ∀ x, 2 ≤ x → x ≤ n → P x
def Acepta (E : Test) (x : Nat) : Prop := ∃ s, E s x
def Plazo (E : Test) (n : Nat) : Prop := ∃ s, Prefijo (E s) n

structure Admisible (E : Test) : Prop where
  persiste : ∀ {s t x}, 2 ≤ x → s ≤ t → E s x → E t x
  cubre : ∀ {x}, 2 ≤ x → Prefijo Llega x → Acepta E x
  reduce : ∀ {s x}, 2 ≤ x → E s x → Menor x

variable {E F : Test}

theorem hasta (a : Admisible E) (n : Nat) :
    Prefijo (Acepta E) n ↔ Plazo E n := by
  constructor
  · induction n with
    | zero => exact fun _ => ⟨0, fun x hx h => by omega⟩
    | succ n ih =>
      intro h
      obtain ⟨s,hs⟩ := ih (fun x hx u => h x hx (by omega))
      by_cases b : 2 ≤ n+1
      · obtain ⟨t,ht⟩ := h _ b (Nat.le_refl _)
        refine ⟨max s t, fun x hx u => ?_⟩
        by_cases l : x ≤ n
        · exact a.persiste hx (Nat.le_max_left s t) (hs _ hx l)
        · have q : x = n+1 := by omega
          subst x
          exact a.persiste b (Nat.le_max_right s t) ht
      · exact ⟨s, fun x hx u => by omega⟩
  · rintro ⟨s,h⟩ x hx u
    exact ⟨s,h x hx u⟩

theorem prefijo_equivalente (a : Admisible E) (n : Nat) :
    Plazo E n ↔ Prefijo Llega n := by
  rw [← hasta a]
  constructor
  · intro h x hx u
    induction x using Nat.strongRecOn with
    | ind x ih =>
      obtain ⟨_,b⟩ := h x hx u
      obtain ⟨y,hy,v,i,j,e⟩ := a.reduce hx b
      have l : Llega y := by
        by_cases p : y = 1
        · exact ⟨0,p⟩
        · exact ih y v (by omega) (by omega)
      obtain ⟨k,g⟩ := l
      obtain ⟨t,_,w⟩ := transfiere e g
      exact ⟨t,w⟩
  · exact fun h x hx u => a.cubre hx (fun y hy v => h y hy (by omega))

theorem mismo_prefijo (a : Admisible E) (b : Admisible F) (n : Nat) :
    Plazo E n ↔ Plazo F n := (prefijo_equivalente a n).trans (prefijo_equivalente b n).symm

/-- m es el primer fallo definitivo de P. -/
def Primero (P : Nat → Prop) (m : Nat) : Prop :=
  2 ≤ m ∧ Prefijo P (m-1) ∧ ¬ P m

theorem corte {P : Nat → Prop} {m : Nat} :
    Primero P m ↔ 2 ≤ m ∧ Prefijo P (m-1) ∧ ¬ Prefijo P m := by
  constructor
  · rintro ⟨u,h,b⟩
    exact ⟨u,h,fun f => b (f m u (Nat.le_refl _))⟩
  · rintro ⟨u,h,b⟩
    refine ⟨u,h,fun g => b (fun x hx v => ?_)⟩
    by_cases e : x = m
    · exact e.symm ▸ g
    · exact h x hx (by omega)

theorem mismo_entero (a : Admisible E) (m : Nat) :
    Primero (Acepta E) m ↔ Primero Llega m := by
  rw [corte, corte, hasta a, hasta a, prefijo_equivalente a, prefijo_equivalente a]

theorem combinar (a : Admisible E) (b : Admisible F) :
    Admisible (fun s x => E s x ∨ F s x) ∧ Admisible (fun s x => E s x ∧ F s x) := by
  constructor
  · refine ⟨fun hx h e => e.imp (a.persiste hx h) (b.persiste hx h), ?_,
      fun hx e => e.elim (a.reduce hx) (b.reduce hx)⟩
    intro x hx g
    obtain ⟨s,h⟩ := a.cubre hx g
    exact ⟨s,Or.inl h⟩
  · refine ⟨fun hx h e => ⟨a.persiste hx h e.1,b.persiste hx h e.2⟩, ?_,
      fun hx e => a.reduce hx e.1⟩
    intro x hx g
    obtain ⟨s,h⟩ := a.cubre hx g
    obtain ⟨t,u⟩ := b.cubre hx g
    exact ⟨max s t,a.persiste hx (Nat.le_max_left _ _) h,
      b.persiste hx (Nat.le_max_right _ _) u⟩

def Raiz (s x : Nat) : Prop := ∃ i ≤ s, iterar i x = 1
def Descenso (s x : Nat) : Prop := ∃ i ≤ s, iterar i x < x
def Cita (s x y : Nat) : Prop := ∃ i ≤ s, ∃ j ≤ s, iterar i x = iterar j y
def Socio (s x : Nat) : Prop := ∃ y, 0 < y ∧ y < x ∧ Cita s x y
def Vecino (s x : Nat) : Prop := Cita s x (x-1)

theorem raiz : Admisible Raiz := by
  constructor
  · rintro s t x _ h ⟨i,b,e⟩
    exact ⟨i, Nat.le_trans b h, e⟩
  · intro x hx h
    obtain ⟨i,e⟩ := h x hx (Nat.le_refl _)
    exact ⟨i,i,Nat.le_refl _,e⟩
  · rintro s x hx ⟨i,_,e⟩
    exact ⟨1, by omega, by omega, i, 0, e⟩

theorem descenso : Admisible Descenso := by
  constructor
  · rintro s t x _ h ⟨i,b,e⟩
    exact ⟨i,Nat.le_trans b h,e⟩
  · intro x hx h
    obtain ⟨i,e⟩ := h x hx (Nat.le_refl _)
    exact ⟨i,i,Nat.le_refl _,by omega⟩
  · rintro s x hx ⟨i,_,e⟩
    exact ⟨iterar i x, positivo (by omega) i, e,i,0,rfl⟩

theorem amplia {s t x y : Nat} (p : s ≤ t) (c : Cita s x y) : Cita t x y := by
  obtain ⟨i,u,j,v,e⟩ := c
  exact ⟨i,by omega,j,by omega,e⟩

theorem socio : Admisible Socio := by
  constructor
  · rintro s t x _ h ⟨y,u,v,c⟩
    exact ⟨y,u,v,amplia h c⟩
  · intro x hx h
    obtain ⟨i,e⟩ := h x hx (Nat.le_refl _)
    exact ⟨i,1,by omega,by omega,i,Nat.le_refl _,0,by omega,e⟩
  · rintro s x _ ⟨y,u,v,i,_,j,_,e⟩
    exact ⟨y,u,v,i,j,e⟩

theorem vecino : Admisible Vecino := by
  constructor
  · exact fun _ h c => amplia h c
  · intro x hx h
    obtain ⟨i,e⟩ := h x hx (Nat.le_refl _)
    have g : Llega (x-1) := by
      by_cases p : x-1 = 1
      · exact ⟨0,p⟩
      · exact h (x-1) (by omega) (by omega)
    obtain ⟨j,u⟩ := g
    exact ⟨max i j,i,by omega,j,by omega,e.trans u.symm⟩
  · rintro s x hx ⟨i,_,j,_,e⟩
    exact ⟨x-1,by omega,by omega,i,j,e⟩

theorem componer {s t x y z : Nat} (p : Cita s x y) (q : Cita t y z) :
    Cita (s+t) x z := by
  obtain ⟨i,u,j,v,e⟩ := p
  obtain ⟨k,r,l,w,h⟩ := q
  exact ⟨i+k,by omega,j+l,by omega,by
    rw [sumar, e, ← sumar, Nat.add_comm j k, sumar k, h, ← sumar, Nat.add_comm l j]⟩

theorem cadena {s n : Nat} (h : Prefijo (Socio s) n)
    (x : Nat) (hx : 0 < x) (u : x ≤ n) : Cita ((x-1)*s) x 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases b : x = 1
    · subst x
      exact ⟨0,by omega,0,by omega,rfl⟩
    obtain ⟨y,hy,v,c⟩ := h x (by omega) u
    have p := componer c (ih y v hy (by omega))
    have r : s+(y-1)*s = y*s := by
      rw [Nat.add_comm, ← Nat.succ_mul, show (y-1).succ = y by omega]
    rw [r] at p
    exact amplia (Nat.mul_le_mul_right _ (by omega)) p

theorem plazo_lineal {n s : Nat} (h : Prefijo (Socio s) n) :
    Prefijo (Raiz ((n-1)*s+1)) n := by
  intro x hx u
  obtain ⟨i,b,j,_,e⟩ := cadena h x (by omega) u
  have v : (x-1)*s ≤ (n-1)*s := Nat.mul_le_mul_right _ (by omega)
  rcases ciclo j with w|w
  · exact ⟨i,by omega,e.trans w⟩
  · exact ⟨i+1,by omega,by rw [iterar,e,w]; rfl⟩

/-- Cualquier selector. La independencia de la densidad se prueba en papel. -/
def Programado (E A : Test) (s x : Nat) : Prop := E s x ∧ (x ≤ s ∨ A s x)

theorem misma_tabla (A : Test) {s x : Nat} (h : x ≤ s) :
    Programado E A s x ↔ E s x := ⟨And.left, fun b => ⟨b,Or.inl h⟩⟩

theorem mismos_veredictos (a : Admisible E) (A : Test) {x : Nat} (hx : 2 ≤ x) :
    Acepta (Programado E A) x ↔ Acepta E x := by
  constructor
  · rintro ⟨s,h,_⟩
    exact ⟨s,h⟩
  · rintro ⟨s,h⟩
    exact ⟨max s x,a.persiste hx (Nat.le_max_left _ _) h, Or.inl (Nat.le_max_right _ _)⟩

theorem programado (a : Admisible E) {A : Test} (p : ∀ {s t x}, s ≤ t → A s x → A t x) :
    Admisible (Programado E A) := by
  refine ⟨?_,fun hx h => (mismos_veredictos a A hx).mpr (a.cubre hx h),
    fun hx h => a.reduce hx h.1⟩
  exact fun hx u h => ⟨a.persiste hx u h.1, h.2.imp (fun g => Nat.le_trans g u) (p u)⟩

#print axioms prefijo_equivalente
#print axioms mismo_prefijo
#print axioms mismo_entero
#print axioms combinar
#print axioms raiz
#print axioms descenso
#print axioms socio
#print axioms vecino
#print axioms plazo_lineal
#print axioms misma_tabla
#print axioms mismos_veredictos
#print axioms programado

end Vicunas.Navidad
