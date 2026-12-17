/- Cadenas máximas finitas de cualquier longitud, incluso cero.
   El parámetro inicial recorre todos los w congruentes a 1 módulo 6. -/
import CadenaUnitaria
namespace LongitudUnitaria
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal FlechaUnitaria CadenaUnitaria

def nodo (z : Nat) := 48*z-5

theorem fuente {z : Nat} (a : 0<z) : Fuente (3*z-1) (nodo z) := by
  have e : 16*(3*z-1)+11=nodo z := by unfold nodo; omega
  have f := marca (3*z-1)
  rw [e] at f
  have r : nodo z%12=7 := by unfold nodo; omega
  have t := (clase (by omega : 0<nodo z)).mpr
    (Or.inr ⟨Or.inr r,_,f,by omega⟩)
  unfold Fuente
  rw [e]
  exact ⟨⟨0,.fin _⟩,t⟩

theorem longitud (k w : Nat) (u : w%2=1) :
    Tramo k (nodo (8^k*w)) ∧ ¬Tramo (k+1) (nodo (8^k*w)) := by
  induction k generalizing w with
  | zero =>
    refine ⟨trivial,?_⟩
    simp only [Nat.pow_zero,Nat.one_mul]
    rintro ⟨t,⟨n,b,rfl,g⟩,_⟩
    have := indice (fuente (by omega : 0<w)) b
    have d := (clase (by omega)).mp g
    rcases d with d|⟨d,_⟩ <;> omega
  | succ k ih =>
    obtain ⟨j,q⟩ := ih (9*w) (by omega)
    have a : 0<8^k*w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have b : 8^k*(9*w)=9*(8^k*w) := Nat.mul_left_comm _ _ _
    have h : Unidad (nodo (8^(k+1)*w)) (nodo (8^k*(9*w))) := by
      rw [Nat.pow_succ',Nat.mul_assoc,b]
      refine ⟨_,fuente (by omega),?_,(fuente (by omega)).2⟩
      unfold nodo
      omega
    refine ⟨⟨_,h,j⟩,?_⟩
    rintro ⟨t,v,l⟩
    rw [siguiente v h] at l
    exact q l

theorem completa (k m : Nat) :
    ∃ s, m<s ∧ Terminal s ∧ (¬∃ t, Unidad t s) ∧ Tramo k s ∧ ¬Tramo (k+1) s := by
  let w := 6*m+1
  have u : w%3=1 := by unfold w; omega
  have b : w≤8^k*w := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have a : 0<8^k*w := by unfold w at *; omega
  have g : (8^k*w)%3≠0 := by
    intro h
    have c : Nat.Coprime 3 (8^k) := (show Nat.Coprime 3 8 by decide).pow_right _
    have := Nat.mod_eq_zero_of_dvd (c.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h))
    omega
  have t := (fuente a).2
  refine ⟨_,?_,t,?_,longitud k w (by unfold w; omega)⟩
  · unfold nodo; unfold w at *; omega
  rw [imagen t]
  unfold nodo
  omega

end LongitudUnitaria
#print axioms LongitudUnitaria.fuente
#print axioms LongitudUnitaria.longitud
#print axioms LongitudUnitaria.completa
