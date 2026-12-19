import BandaParejas
import RedondeoSeis

/-!
  Comparación de alturas sin margen asintótico. La desigualdad estricta
  utiliza el +1 de RedondeoSeis.cota. También vale antes de agotar los bits.
-/
namespace Parejas
open Salidas
variable {x y k B : ℕ}

theorem domina (hk : 2^k ≤ x) (hy : y ≤ x+1)
    (h : Reinicios.peso k y + B < Reinicios.peso k x) :
    3^B*iterar k y < iterar k x := by
  have hw := CuatroImpares.cota_peso k y
  have he : k = Reinicios.peso k y + (k-Reinicios.peso k y) := by omega
  have hl : y + 2^(k-Reinicios.peso k y) ≤ 3*x := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k (Reinicios.peso k y))
    have := Nat.pow_pos (n:=k) (by decide : 0 < 2)
    omega
  have h1 := RedondeoSeis.cota he
  have h2 : 2^k*iterar k y < 3^Reinicios.peso k y*(3*x) := by
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : iterar k y < iterar k y+1)
      (by positivity)) (h1.trans (Nat.mul_le_mul_left _ hl))
  have h3 : 3^(Reinicios.peso k y+B+1) ≤ 3^Reinicios.peso k x :=
    Nat.pow_le_pow_right (by decide) h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  rw [mul_left_comm]
  refine (Nat.mul_lt_mul_of_pos_left h2 (by positivity : 0<3^B)).trans_le ?_
  refine le_trans ?_ ((Nat.mul_le_mul_right x h3).trans (Precio.inferior k x))
  rw [pow_succ,pow_add]
  exact le_of_eq (by ac_rfl)

def distancia (B k x : ℕ) :=
  3^B*iterar k x < iterar k (x+1) ∨ 3^B*iterar k (x+1) < iterar k x

theorem lejos (hk : 2^k ≤ x) (h : B < diferencia k x) : distancia B k x := by
  unfold diferencia Nat.dist at h
  rcases le_total (Reinicios.peso k x) (Reinicios.peso k (x+1)) with u|u
  · exact .inl (domina (by omega) (by omega) (by omega))
  exact .inr (domina hk (by omega) (by omega))

theorem log_lejos (hx : 0 < x) (h : B < diferencia (Nat.log 2 x) x) :
    distancia B (Nat.log 2 x) x := lejos (Nat.pow_log_le_self 2 hx.ne') h

#print axioms domina
#print axioms lejos
#print axioms log_lejos
end Parejas
