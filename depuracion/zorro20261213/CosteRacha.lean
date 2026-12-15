/- Entrada al final de una racha de impares sin suponer un padre,
   una primera racha, ni una cota inferior para el peso físico. -/
import RigidezCoste
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

theorem pasaCoste {H L B d p : Nat} (b : H+2≤p+B) (a : d≤H)
    (g : 2^d*3^(p+L)≤9*2^(H+L)*3^d) : 3^L≤2^L*3^B := by
  have f := cambiar (a:=H+L) (b:=d+2) (c:=d+L) (d:=H+2) (by omega) (by omega)
  have u : 2^d*3^(p+L)≤2^(d+L)*3^(H+2) := by
    apply Nat.le_trans g
    rw [show 9*2^(H+L)*3^d=2^(H+L)*3^(d+2) by
      rw [Nat.pow_add 3 d 2,show 9=3^2 by decide]; ac_rfl]
    exact f
  have v := Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=3) (by decide) b))
  rw [Nat.pow_add 3 p L,←Nat.mul_assoc,Nat.pow_add 2,Nat.pow_add 3 p B,
      show 2^d*2^L*(3^p*3^B)=2^d*3^p*(2^L*3^B) by ac_rfl] at v
  exact Nat.le_of_mul_le_mul_left v (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))

theorem paresPrevios {H L B p j w : Nat} (b : H+2≤p+B) (a : w≤j)
    (g : 2^(j+1)*3^(p+L-w)≤9*2^(H+L)) : j-w≤B := by
  have q := Nat.pow_le_pow_left (by decide : 2≤3) (p+L-w)
  have t := Nat.le_trans (Nat.mul_le_mul_left _ q) g
  rw [←Nat.pow_add] at t
  apply Nat.le_of_not_gt
  intro v
  have l := Nat.pow_le_pow_right (n:=2) (by decide) (show H+L+4≤j+1+(p+L-w) by omega)
  rw [Nat.pow_add 2 (H+L) 4] at l
  have := Nat.two_pow_pos (H+L)
  omega

theorem cuestaPar {H L B p j m y : Nat}
    (b : H+2≤p+B) (hp : 2≤p) (d : 3^L ∣ y+1)
    (r : iterar j m=2*y) (w : peso j m≤p+L)
    (g : 2^(j+1)*3^(p+L-peso j m)≤9*2^(H+L)) :
    3^L≤2^L*3^B := by
  let f := peso j m
  let e := j-f
  have a : f≤j := cantidad _ _
  have t : e≤B := paresPrevios b a g
  have l := lejos (j:=j) (m:=m) (c:=min f L) (Nat.min_le_left _ _)
    (z:=2*(y+1)) (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (Nat.min_le_right f L)) d) 2) (by omega)
  rw [show dist (iterar j m+1) (2*(y+1))=1 by unfold dist; omega,Nat.mul_one] at l
  change 3^(min f L)≤2^(min f L)*3^e at l
  by_cases u : L≤f
  · rw [Nat.min_eq_right u] at l
    exact Nat.le_trans l (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) t))
  rw [Nat.min_eq_left (by omega : f≤L)] at l
  apply pasaCoste b (show e≤H from paresPrevios (by omega : H+2≤p+H) a g)
  have x := Nat.mul_le_mul_left (2^e*3^(p+L-f)) l
  rw [Nat.mul_assoc,←Nat.pow_add,show p+L-f+f=p+L by unfold f; omega] at x
  have z : 2^j*3^(p+L-f)≤9*2^(H+L) := by
    change 2^(j+1)*3^(p+L-f)≤_ at g
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) g
  refine Nat.le_trans x ?_
  have v := Nat.mul_le_mul_right (3^e) z
  rw [show j=e+f by unfold e; omega,Nat.pow_add] at v
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) v

#print axioms pasaCoste
#print axioms paresPrevios
#print axioms cuestaPar
end RamaImpar
