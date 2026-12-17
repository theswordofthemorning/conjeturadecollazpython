/- Colorear los índices a según la clase de 2a−1.
   Los caminos conservan cualquier propiedad constante en cada clase. -/
import PasosLazo
open PasosLazo

namespace BandaLazo
open Ramas Banda
variable {C : Nat → Prop} {v Y M : Nat}

def Iguales (C : Nat → Prop) (q : Nat) := C q ↔ C (2*q)
def Test (p : Afin) := UnaClase.permite 24 19 p
def Vale (f : Afin → Bool) (C : Nat → Prop) (v : Nat) :=
  ∀ p, 0<p.2 → f p=true → Iguales C (valor p v)

theorem sentido {f : Afin → Bool} {p q : Afin} (hc : Respeta C M)
    (h : Vale f C v) (hp : 0<p.2) (l : 2*valor p v≤M) (u : 2*valor q v≤M)
    (e : avance f p q=true) : C (valor p v) ↔ C (valor q v) := by
  simp only [avance,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  unfold valor at *
  rcases e with ((⟨a,b⟩|⟨a,b⟩)|⟨a,b⟩)|⟨t,g⟩
  · rw [a,Nat.mul_assoc] at u ⊢
    rw [show 4*(p.1*v)+q.2=4*(p.1*v+p.2)-1 by omega]
    exact hc (PasosLazo.menos (by omega) (by omega))
  · have := congrArg (fun n => n*v) a
    simp only [Nat.mul_assoc] at this
    exact hc (PasosLazo.cambio (by omega) (by omega) u)
  · have := congrArg (fun n => n*v) a
    simp only [Nat.mul_assoc] at this
    exact hc (PasosLazo.mas (by omega) l)
  have w := h p hp t
  unfold Iguales valor at w
  rcases g with ⟨a,b⟩|⟨a,b⟩
  · rw [a,Nat.mul_assoc,b,← Nat.mul_add]
    exact w
  · rw [a,Nat.mul_assoc,b,← Nat.mul_add] at u ⊢
    exact w.trans (hc (PasosLazo.cambio (by omega) (by omega) u))

theorem unir {f : Afin → Bool} {p q : Afin} (hc : Respeta C M)
    (h : Vale f C v) (e : arista f p q=true)
    (l : 2*valor p v≤M) (u : 2*valor q v≤M) :
    C (valor p v) ↔ C (valor q v) := by
  simp only [arista,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with ⟨⟨a,b⟩,g|g⟩
  · exact sentido hc h a l u g
  · exact (sentido hc h b u l g).symm

theorem camino {f : Afin → Bool} (hc : Respeta C M) (h : Vale f C v)
    {p z : Afin} {qs : List Afin} {k : Nat} {origen : Afin}
    (e : valido f p z qs=true) (t : k*valor origen v≤M)
    (b : (p::z::qs).all (Dentro k origen)=true) :
    C (valor p v) ↔ C (valor z v) := by
  simp only [List.all_cons,Bool.and_eq_true] at b
  induction qs generalizing p with
  | nil => exact unir hc h e (cota b.1 t) (cota b.2.1 t)
  | cons q qs ih =>
    rw [valido,Bool.and_eq_true] at e
    rw [List.all_cons,Bool.and_eq_true] at b
    exact (unir hc h e.1 (cota b.1 t) (cota b.2.2.1 t)).trans
      (ih e.2 ⟨b.2.2.1,b.2.1,b.2.2.2⟩)

def Filtro (a b : Nat) (p : Afin) :=
  Test p && 2*a ≤ p.1 && 2*b ≤ p.2 && p.1 ≤ 384*a && p.2 ≤ 384*b
def Tramo (C : Nat → Prop) (q : Nat) :=
  ∀ u, u%24=19 → 2*q≤u → u≤384*q → Iguales C u
def Hoja (a b : Nat) :=
  ∀ (C : Nat → Prop) (v M : Nat), Respeta C M → 2304*(a*v+b)≤M → Tramo C (a*v+b) → Iguales C (a*v+b)

theorem resto {p : Afin} (e : Test p=true) (v : Nat) : valor p v%24=19 := by
  simp only [Test,UnaClase.permite,Bool.and_eq_true,beq_iff_eq] at e
  have d : 24 ∣ p.1*v := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e.1) (Nat.dvd_mul_right _ v)
  rw [valor,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mod_mod,e.2]

theorem cert {a b : Nat} (qs : List Afin)
    (e : valido (Filtro a b) (a,b) (2*a,2*b) qs=true)
    (d : ((a,b)::(2*a,2*b)::qs).all (Dentro 2304 (a,b))=true) : Hoja a b := by
  intro C v M hc tope t
  have h : Vale (Filtro a b) C v := by
    intro p _ g
    simp only [Filtro,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨r,i⟩,j⟩,k⟩,l⟩ := g
    have ii := Nat.mul_le_mul_right v i
    have kk := Nat.mul_le_mul_right v k
    rw [Nat.mul_assoc] at ii kk
    exact t _ (resto r v) (by unfold valor; omega) (by unfold valor; omega)
  simpa only [valor,Nat.mul_assoc,Nat.mul_add,Iguales] using camino hc h e (origen:=(a,b)) (k:=2304) tope d

theorem partir {a b : Nat} (l : Hoja (2*a) b) (r : Hoja (2*a) (b+a)) : Hoja a b := by
  intro C v M hc tope t
  rcases ramas_paridad a b v with e|e <;> rw [e] at tope t ⊢
  · exact l C _ M hc tope t
  · exact r C _ M hc tope t

def Zona (C : Nat → Prop) (Y : Nat) :=
  ∀ u, u%24=19 → Y≤u → u≤384*Y → Iguales C u

theorem propaga (tabla : Hoja 24 19) (hc : Respeta C M) (hm : 2304*Y≤M) (z : Zona C Y) :
    ∀ q, q%24=19 → q≤384*Y → Iguales C q := by
  suffices h : ∀ d q, Y≤q+d → q%24=19 → q≤384*Y → Iguales C q from
    fun q => h Y q (by omega)
  intro d
  induction d with
  | zero => exact fun q l r u => z q r l u
  | succ d ih =>
    intro q l r u
    by_cases e : Y≤q
    · exact z q r e u
    have eq : 24*(q/24)+19=q := by omega
    have t : Tramo C q :=
      fun w rw b c => ih w (by omega) rw (by omega)
    rw [← eq] at t ⊢
    exact tabla C _ M hc (by omega) t

#print axioms cert
#print axioms propaga
end BandaLazo

namespace BandaLazo.Bajar
open Banda Ramas
variable {C : Nat → Prop} {Y M : Nat}

def Filtro (a b : Nat) (p : Afin) :=
  Test p && 2*p.1 ≤ 517*a && 2*p.2 ≤ 517*b

def Hoja (a b : Nat) :=
  ∀ (C : Nat → Prop) (v M : Nat), Respeta C M → 1551*(a*v+b)≤M → 1<a*v+b →
    (∀ u, u%24=19 → 2*u≤517*(a*v+b) → Iguales C u) →
    ∃ z, 0<z ∧ z<a*v+b ∧ (C (a*v+b) ↔ C z)

theorem cert {a b : Nat} (z : Afin) (qs : List Afin)
    (e : valido (Filtro a b) (a,b) z qs=true)
    (d : ((a,b)::z::qs).all (Dentro 1551 (a,b))=true)
    (p : 0<z.2 ∧ z.1≤a ∧ (z.2<b ∨ (z.2=b ∧ b=1 ∧ z.1<a))) : Hoja a b := by
  intro C v M hc tope g t
  have h : Vale (Filtro a b) C v := by
    intro u _ hh
    simp only [Filtro,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨r,i⟩,j⟩ := hh
    have ii := Nat.mul_le_mul_right v i
    rw [Nat.mul_assoc,Nat.mul_assoc] at ii
    exact t _ (resto r v) (by unfold valor; omega)
  refine ⟨valor z v,by unfold valor; omega,?_,camino hc h e (origen:=(a,b)) (k:=1551) tope d⟩
  unfold valor
  have := Nat.mul_le_mul_right v p.2.1
  rcases p.2.2 with l|⟨l,w,k⟩
  · omega
  · have u : 0<v := Nat.pos_of_ne_zero (by intro j; rw [j,Nat.mul_zero] at g; omega)
    have := Nat.mul_lt_mul_of_pos_right k u
    omega

theorem partir {a b : Nat} (l : Hoja (2*a) b) (r : Hoja (2*a) (b+a)) : Hoja a b := by
  intro C v M hc tope g t
  rcases ramas_paridad a b v with e|e <;> rw [e] at tope t g ⊢
  · exact l C _ M hc tope g t
  · exact r C _ M hc tope g t

def Tabla := ∀ b, 0<b → b≤24 → Hoja 24 b

theorem domina (sube : BandaLazo.Hoja 24 19) (baja : Tabla)
    (hc : Respeta C M) (hm : 2304*Y≤M) (z : Zona C Y) :
    ∀ a, 0<a → 517*a≤768*Y → (C a ↔ C 1) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro p e
    by_cases h : a=1
    · rw [h]
    let b := (a-1)%24+1
    have eq : 24*((a-1)/24)+b=a := by unfold b; omega
    have t := baja b (by unfold b; omega) (by unfold b; omega) C ((a-1)/24) M hc
    rw [eq] at t
    obtain ⟨u,v,w,j⟩ := t (by omega) (by omega) (fun q l r => propaga sube hc hm z q l (by omega))
    exact j.trans (ih u w v (by omega))

theorem frontera (sube : BandaLazo.Hoja 24 19) (baja : Tabla)
    (hc : Respeta C M) (hm : 2304*Y≤M) {a : Nat} (p : 0<a) (e : 517*a≤768*Y) (g : ¬(C a ↔ C 1)) :
    ∃ u, u%24=19 ∧ Y≤u ∧ u≤384*Y ∧ ¬Iguales C u := by
  apply Classical.byContradiction
  intro h
  exact g (domina sube baja hc hm (Y:=Y) (fun u d i j =>
    Classical.byContradiction (fun f => h ⟨u,d,i,j,f⟩)) a p e)

#print axioms cert
#print axioms domina
#print axioms frontera
end BandaLazo.Bajar
