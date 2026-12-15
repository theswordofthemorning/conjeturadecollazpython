/- Tritonas. Pérdidas de Corto al mantener el origen y aumentar el tope. -/
import Empates
import Vigentes
namespace TresMarcas.Ultimo
open IgualdadIdentitaria Salidas Intercambios QuinceMenos Orden

theorem heredaCorto {h x : Nat} (a : Corto h x) (k : Nat) :
    Corto (h+k) x ↔ ¬Cerca h k x := by
  constructor
  · intro u
    unfold Corto at u
    unfold Cerca
    omega
  · intro u
    unfold Cerca at u
    obtain ⟨_,_,z,j,hz,dz,r,c⟩ := a
    refine ⟨by omega,by omega,z,j+k,hz,dz,by omega,?_⟩
    unfold Coincide
    rw [sumar h,sumar h,sumar j,sumar j]
    rcases c with ⟨v,w⟩|⟨v,w⟩
    · exact Or.inl ⟨congrArg _ v,congrArg _ w⟩
    exact Or.inr ⟨congrArg _ v,congrArg _ w⟩

theorem costeBorde {h k v b : Nat} (piso : 2^h*b ≤ v) (bajo : iterar (h+k) v ≤ 2) :
    3^Reinicios.peso (h+k) v * b ≤ 2^(k+1) := by
  have u := Nat.le_trans (Nat.mul_le_mul_left (3^Reinicios.peso (h+k) v) piso)
    (Nat.le_trans (Vigentes.pendiente (h+k) v) (Nat.mul_le_mul_left (2^(h+k)) bajo))
  rw [Nat.mul_left_comm, Nat.pow_add, Nat.mul_assoc (2^h), ← Nat.pow_succ] at u
  exact Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))

theorem perdidaCorto {h k x : Nat} (p : 2^h ≤ x)
    (a : Corto h x) (b : ¬Corto (h+k) x) :
    (iterar (h+k) x ≤ 2 ∧ 3^Reinicios.peso (h+k) x ≤ 2^(k+1)) ∨
    (iterar (h+k) (3*x+2) ≤ 2 ∧ 3^Reinicios.peso (h+k) (3*x+2)*3 ≤ 2^(k+1)) := by
  have u : Cerca h k x := by
    apply Classical.byContradiction
    exact fun c => b ((heredaCorto a k).mpr c)
  rcases u with l|r
  · left
    exact ⟨l, by simpa using costeBorde (b := 1) (by simpa using p) l⟩
  right
  exact ⟨r, costeBorde (b := 3) (by omega) r⟩

theorem perdidaCuatro {h x : Nat} (p : 2^h ≤ x)
    (a : Corto h x) (b : ¬Corto (h+4) x) :
    Reinicios.peso (h+4) x ≤ 3 ∨ Reinicios.peso (h+4) (3*x+2) ≤ 2 := by
  rcases perdidaCorto p a b with ⟨_,u⟩|⟨_,u⟩
  · left
    apply Nat.le_of_not_gt; intro h'
    have v := Nat.pow_le_pow_right (by decide : 0<3)
      (show 4 ≤ Reinicios.peso (h+4) x by omega)
    omega
  right
  apply Nat.le_of_not_gt; intro h'
  have v := Nat.pow_le_pow_right (by decide : 0<3)
    (show 3 ≤ Reinicios.peso (h+4) (3*x+2) by omega)
  omega

#print axioms heredaCorto
#print axioms costeBorde
#print axioms perdidaCorto
#print axioms perdidaCuatro

theorem ceroPeso {h x : Nat} (a : Reinicios.peso h x = 0) :
    2^h * iterar h x = x := by
  induction h generalizing x with
  | zero => simp [iterar]
  | succ h ih =>
    rw [Reinicios.peso] at a
    have e := ih (x := T x) (by omega)
    rw [iterar, Nat.pow_succ', Nat.mul_assoc, e]
    unfold T
    split <;> omega

theorem unoPeso {h x : Nat} (a : Reinicios.peso h x = 1) :
    ∃ r<h, 3*x + 2^r = 2^h * iterar h x := by
  induction h generalizing x with
  | zero => simp [Reinicios.peso] at a
  | succ h ih =>
    rw [Reinicios.peso] at a
    rw [iterar, Nat.pow_succ', Nat.mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · obtain ⟨r,l,v⟩ := ih (x := T x) (by omega)
      refine ⟨r+1,by omega,?_⟩
      rw [Nat.pow_succ, ← v]
      unfold T
      split <;> omega
    · have g := ceroPeso (x := T x) (h := h) (by omega)
      refine ⟨0,by omega,?_⟩
      rw [g]
      unfold T
      split <;> omega

theorem pierdeUno {h x : Nat} (hh : 2≤h) (s : S x) (p : 2^h ≤ x) (q : x<2^(h+1))
    (a : Corto h x) (b : ¬Corto (h+1) x) :
    iterar h x=4 ∧ Reinicios.peso h x=1 ∧
    ∃ r<h, 2≤r ∧ 3*x+2^r=2^(h+2) := by
  have borde (v : Nat) (u : 2<iterar h v) (e : iterar (h+1) v≤2) : iterar h v=4 := by
    rw [sumar,iterar,iterar] at e
    unfold T at e
    split at e <;> omega
  have par := s.2.1
  have izq : iterar h x=4 := by
    have g : Cerca h 1 x := Classical.byContradiction (fun c => b ((heredaCorto a 1).mpr c))
    rcases g with l|r
    · exact borde x a.1 l
    have y := borde _ a.2.1 r
    have t : 1 ≤ Reinicios.peso h (3*x+2) := by
      obtain ⟨k,e⟩ : ∃ k, h=k+1+1 := ⟨h-2,by omega⟩
      rw [e,Reinicios.peso,Reinicios.peso]
      unfold T
      split <;> omega
    have f := Vigentes.pendiente h (3*x+2)
    rw [y] at f
    have j := Nat.le_trans (Nat.mul_le_mul_right (3*x+2)
      (Nat.pow_le_pow_right (by decide : 0<3) t)) f
    omega
  have peso : Reinicios.peso h x = 1 := by
    by_cases bajo : Reinicios.peso h x=0
    · have z := ceroPeso bajo
      rw [izq] at z
      rw [Nat.pow_succ] at q
      omega
    have f := Vigentes.pendiente h x
    rw [izq] at f
    by_cases alto : 2 ≤ Reinicios.peso h x
    · have j := Nat.le_trans (Nat.mul_le_mul_right x
        (Nat.pow_le_pow_right (by decide : 0<3) alto)) f
      omega
    omega
  obtain ⟨r,l,v⟩ := unoPeso peso
  rw [izq] at v
  refine ⟨izq,peso,r,l,?_,by rw [Nat.pow_add]; exact v⟩
  have u : 4 ∣ 2^r := by omega
  apply Nat.le_of_not_gt
  intro g
  rcases (show r=0 ∨ r=1 by omega) with e|e <;> rw [e] at u <;> omega

theorem ejemploUno : Corto 13 10880 ∧ ¬Corto 14 10880 ∧ Coincide 14 11 10880 452 := by
  refine ⟨⟨by decide,by decide,452,10,by decide,by decide,by decide,?_⟩,?_,?_⟩
  · exact Or.inl ⟨by decide,by decide⟩
  · intro u
    have v := u.1
    rw [show iterar 14 10880 = 2 by decide] at v
    omega
  exact Or.inl ⟨by decide,by decide⟩

#print axioms ceroPeso
#print axioms unoPeso
#print axioms pierdeUno
#print axioms ejemploUno

end TresMarcas.Ultimo
