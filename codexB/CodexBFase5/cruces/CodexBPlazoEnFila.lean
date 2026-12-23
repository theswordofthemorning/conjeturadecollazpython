import CodexBPrecioDeFila

/- Codex B · El mínimo de pendiente se elige ahora sólo entre
   los d ≤ D. La lista sigue conteniendo todos los sufijos de
   cada camino y la cota del sumando sigue siendo aplicable. -/
namespace CodexBPlazoEnFila
open Salidas Reinicios CodexBMenorPaso CodexBVentajaInicial
attribute [local irreducible] T iterar peso
variable {D w z x A y B n : ℕ}

def Lista (D z w y B : ℕ) :=
  ∃ d≤D, iterar d y=z ∧ peso d y≤w ∧ B=2^d*3^(w-peso d y)

def Primero (D z w x A : ℕ) :=
  Lista D z w x A ∧ (∀ y B, Lista D z w y B → A≤B) ∧
    ∀ y, Lista D z w y A → x≤y

def Pierde (D z w x A : ℕ) :=
  ∃ y B, Lista D z w y B ∧ B≤A ∧ (B=A → y<x)

theorem ruta (h : Lista D z w y B) : Ruta z w y B := by
  obtain ⟨d,_,e⟩ := h
  exact ⟨d,e⟩

theorem existe (D z w : ℕ) : ∃ x A, Primero D z w x A := by
  classical
  have r : ∃ A, ∃ m, Lista D z w m A :=
    ⟨3^w,z,0,by omega,by rw [iterar],by rw [peso];omega,by simp [peso]⟩
  have s := Nat.find_spec r
  exact ⟨Nat.find s,Nat.find r,Nat.find_spec s,
    fun y B g=>Nat.find_min' r ⟨y,g⟩,fun y h=>Nat.find_min' s h⟩

theorem ventaja (g : Primero D z w x A) (h : Lista D z w y B) :
    3*x≤3*y+w := by
  have l := g.2.1 _ _ h
  have b := positiva (ruta h)
  obtain ⟨d,k,t,s,p⟩ := h
  have m : ConTope z w A d :=
    fun u i e v r=>g.2.1 _ _ ⟨i,e.trans k,v,r,rfl⟩
  apply Nat.le_of_mul_le_mul_right _ b
  rw [add_mul]
  apply (margen (ruta g.1) m t s p).trans
  rw [show 3*y*B=3*B*y by ring]
  exact Nat.add_le_add (Nat.mul_le_mul_right y (Nat.mul_le_mul_left 3 l)) (Nat.mul_le_mul_right B s)

theorem gana (g : Primero D z w x A) (h : Lista D z w y B) (f : w<3*n) :
    x+A*n<y+B*n ∨ (x=y ∧ A=B) := by
  rcases (g.2.1 _ _ h).eq_or_lt with e|e
  · subst B
    rcases (g.2.2 _ h).eq_or_lt with l|l
    · exact .inr ⟨l,rfl⟩
    exact .inl (Nat.add_lt_add_right l _)
  have v := ventaja g h
  have b := Nat.mul_le_mul_right n (show A+1≤B from e)
  rw [add_mul,one_mul] at b
  exact .inl (by omega)

theorem primera (r : Lista D z w x A) :
    Pierde D z w x A ↔ ¬Primero D z w x A := by
  constructor
  · rintro ⟨y,B,g,l,p⟩ h
    have e := le_antisymm l (h.2.1 _ _ g)
    subst B
    exact (p rfl).not_ge (h.2.2 _ g)
  intro t
  obtain ⟨m,C,h⟩ := existe D z w
  refine ⟨_,_,h.1,h.2.1 _ _ r,?_⟩
  intro v
  subst A
  exact (h.2.2 _ r).lt_of_ne (by rintro rfl;exact t h)

theorem comparacion (r : Lista D z w x A) (f : w<3*n) :
    Pierde D z w x A ↔ ∃ y B, Lista D z w y B ∧ y+B*n<x+A*n := by
  rw [primera r]
  constructor
  · intro t
    obtain ⟨m,C,h⟩ := existe D z w
    exact ⟨_,_,h.1,(gana h r f).resolve_right (by rintro ⟨rfl,rfl⟩;exact t h)⟩
  rintro ⟨y,B,h,l⟩ t
  exact (gana t h f).elim (fun e=>l.not_ge e.le) (by rintro ⟨rfl,rfl⟩;exact l.ne rfl)

theorem traduce (r : Lista D z w x A) (f : w<3*n) :
    Pierde D z w x A ↔ ∃ v d, 0<v ∧ v<x+A*n ∧ d≤D ∧
        iterar d v=z+3^w*n ∧ peso d v≤w := by
  rw [comparacion r f]
  constructor
  · rintro ⟨y,B,h,l⟩
    have p := positiva (ruta h)
    have q : 0<n := by omega
    obtain ⟨d,e,g,s,b⟩ := h
    refine ⟨_,d,by exact (by positivity : 0<y+B*n),l,e,?_⟩
    rw [b,mul_assoc,(alzar _ _ _).1,(alzar _ _ _).2,g,←mul_assoc,←pow_add,
      Nat.add_sub_of_le s]
    exact ⟨rfl,s⟩
  rintro ⟨v,d,_,l,e,g,s⟩
  let b := 2^d*3^(w-peso d v)
  have t : b*n≤v := by
    by_contra! h
    unfold b at h
    rw [mul_assoc] at h
    have c := CodexBResiduoTrazo.tamano h
    rw [g,←mul_assoc,←pow_add,Nat.add_sub_of_le s] at c
    omega
  obtain ⟨y,u⟩ := Nat.exists_eq_add_of_le t
  rw [add_comm] at u
  refine ⟨y,b,⟨d,e,?_⟩,by rw [←u];exact l⟩
  have a : v=y+2^d*(3^(w-peso d v)*n) := by rw [←mul_assoc];exact u
  obtain ⟨i,j⟩ := alzar d y (3^(w-peso d v)*n)
  rw [←a] at i j
  rw [←j,←mul_assoc,←pow_add,Nat.add_sub_of_le s,g] at i
  exact ⟨(Nat.add_right_cancel i).symm,j ▸ s,by rw [←j]⟩

end CodexBPlazoEnFila
#print axioms CodexBPlazoEnFila.ventaja
#print axioms CodexBPlazoEnFila.gana
#print axioms CodexBPlazoEnFila.primera
#print axioms CodexBPlazoEnFila.comparacion
#print axioms CodexBPlazoEnFila.traduce
