/- Combinar el margen de la pendiente y el coste del desvío. -/
import DesvioBloque
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem margenBloque {w B c j v P : Nat} (u : v≤j) (a : v≤c)
    (l : c≤w) (p : w+2≤P) (b : 2^j*3^(P-v)≤9*2^(w+B)) :
    3^(c-v)*3^(j-v)≤2^(c-v)*3^B := by
  have d := cambiar (a:=j+(w-c)) (b:=c-v+2) (c:=j) (d:=w+2-v) (by omega) (by omega)
  have t := Nat.le_trans d (Nat.le_trans (Nat.mul_le_mul_left (2^j)
    (Nat.pow_le_pow_right (n:=3) (by decide) (show w+2-v≤P-v by omega))) b)
  have m : 2^(j-v)*3^(c-v)≤2^(c-v+B) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^(v+(w-c))*9 from
      Nat.mul_pos (Nat.two_pow_pos _) (by decide))
    rw [show j+(w-c)=v+(w-c)+(j-v) by omega, Nat.pow_add 2 _ (j-v),Nat.pow_add 3 _ 2,
        show w+B=v+(w-c)+(c-v+B) by omega,Nat.pow_add 2 _ (c-v+B),show (3:Nat)^2=9 by decide] at t
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))
  have h := Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by decide : 2≤3) (c-v))) m
  rw [←Nat.pow_add] at h
  have i : j-v≤B := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
    omega
  have f := cambiar (a:=c-v+B) (b:=j-v) (c:=j-v+(c-v)) (d:=B) (by omega) (by omega)
  have q := Nat.le_trans (Nat.mul_le_mul_right (3^(j-v)) m) f
  rw [Nat.mul_assoc,Nat.pow_add 2 (j-v),Nat.mul_assoc] at q
  exact Nat.le_of_mul_le_mul_left q (Nat.two_pow_pos _)

theorem frenaBloque {w B c j m d P : Nat}
    (l : c≤w) (p : w+2≤P) (b : 2^j*3^(P-peso j m)≤9*2^(w+B))
    (fd : FueraBloque d) (hz : 3^c ∣ 11*(iterar j m+1)+d) :
    11*3^c≤2^c*3^(B+1)*d := by
  have u := cantidad j m
  by_cases a : c≤peso j m
  · have e : j-peso j m≤B+1 := by
      have h := Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by decide : 2≤3) (P-peso j m))) b
      rw [←Nat.pow_add] at h
      apply Nat.le_of_not_gt
      intro q
      have z := Nat.pow_le_pow_right (n:=2) (by decide)
        (show w+B+4≤j+(P-peso j m) by omega)
      rw [Nat.pow_add 2 _ 4] at z
      have := Nat.two_pow_pos (w+B)
      omega
    exact Nat.le_trans (desvioBloque fd a hz) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e)))
  have i : peso j m≤c := by omega
  have f := desvioBloque fd (Nat.le_refl _) (Nat.dvd_trans (Nat.pow_dvd_pow 3 i) hz)
  have g := margenBloque u i l p b
  have x := Nat.mul_le_mul_right (3^(c-peso j m)) f
  have y := Nat.mul_le_mul_left (2^peso j m*d) g
  have s := Nat.le_trans x (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) y)
  rw [Nat.mul_assoc 11,←Nat.pow_add,Nat.add_sub_of_le i] at s
  have t := Nat.mul_le_mul_right d (Nat.mul_le_mul_left (2^c)
    (Nat.pow_le_pow_right (n:=3) (by decide) (show B≤B+1 by omega)))
  apply Nat.le_trans s
  apply Nat.le_trans _ t
  conv => rhs; lhs; lhs; rw [←Nat.add_sub_of_le i, Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms margenBloque
#print axioms frenaBloque
end RamaImpar
