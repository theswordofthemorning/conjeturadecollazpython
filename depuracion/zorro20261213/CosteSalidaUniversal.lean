/- El margen se mide desde cualquier corte por el número de pares
   iniciales B y posteriores E. Se admiten también los lados derechos. -/
import RigidezVecino
import RamaControl
namespace RamaImpar.Universal
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 5200000
attribute [local irreducible] iterar peso T

def Umbral (B E s : Nat) : Prop :=
  E<s ∧ 2^(s-E)*3^(B+1+2*E)<3^s

theorem coste {H p B E s e : Nat} (b : H+2≤p+B) (l : e≤H+1+E)
    (u : Umbral B E s) (a : 2^e*3^(p+s)≤9*2^(H+s)*3^(e+E)) : False := by
  obtain ⟨m,g⟩ := u
  have c := cambiar (a:=H+s) (b:=2+e+E) (c:=e+(s-E-1)) (d:=H+3+2*E)
    (by omega) (by omega)
  have f : 9*2^(H+s)*3^(e+E)=2^(H+s)*3^(2+e+E) := by
    rw [show 2+e+E=2+(e+E) by omega,Nat.pow_add 3 2,show 9=3^2 by decide]
    ac_rfl
  rw [f] at a
  have d := Nat.le_trans a c
  have j := Nat.pow_le_pow_right (n:=2) (by decide) (show e+(s-E-1)≤e+(s-E) by omega)
  have k := Nat.pow_le_pow_right (n:=3) (by decide) (show H+3+2*E≤p+(B+1+2*E) by omega)
  have r := Nat.le_trans d (Nat.mul_le_mul j k)
  rw [Nat.pow_add 3 p,Nat.pow_add 2 e,Nat.pow_add 3 p] at r
  have y := Nat.lt_of_le_of_lt r (Nat.lt_of_le_of_lt
    (Nat.le_of_eq (show 2^e*2^(s-E)*(3^p*3^(B+1+2*E))=2^e*(3^p*(2^(s-E)*3^(B+1+2*E))) by ac_rfl))
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left g (Nat.pow_pos (by decide))) (Nat.two_pow_pos _)))
  exact Nat.lt_irrefl _ y

theorem reloj {H p B s h u j m : Nat} (b : H+2≤p+B) (a : Umbral B (h-u-1) s)
    (c : 2^j*3^(p+s+u-peso j m)≤9*2^(H+s+h)) : h≤j := by
  apply Nat.le_of_not_gt
  intro no
  have w := cantidad j m
  have l := cambiar (a:=h) (b:=p+s) (c:=j) (d:=p+s+h-j) (by omega) (by omega)
  have z := Nat.pow_le_pow_right (n:=3) (by decide)
    (show p+s+h-j≤p+s+u-peso j m+(h-u) by omega)
  have k := Nat.le_trans l (Nat.mul_le_mul_left _ z)
  rw [Nat.pow_add 3 _ (h-u), ←Nat.mul_assoc _ _ (3^(h-u))] at k
  have g := Nat.le_trans k (Nat.mul_le_mul_right (3^(h-u)) c)
  rw [Nat.pow_add 2 _ h,Nat.mul_comm (2^(H+s)),←Nat.mul_assoc 9,Nat.mul_comm 9,
      Nat.mul_assoc (2^h),Nat.mul_assoc (2^h)] at g
  have q := Nat.le_of_mul_le_mul_left g (Nat.two_pow_pos h)
  let E := h-u-1
  have l1 : h-u≤E+1 := by unfold E; omega
  have t := cambiar (a:=H+s) (b:=2+(h-u)) (c:=s-E)
      (d:=H+2+(h-u)+E) (by omega) (by have : E<s := a.1; omega)
  rw [show 9*2^(H+s)*3^(h-u)=2^(H+s)*3^(2+(h-u)) by
        rw [Nat.pow_add 3 2,show 9=3^2 by decide]; ac_rfl] at q
  have t1 := Nat.pow_le_pow_right (n:=3) (by decide)
    (show H+2+(h-u)+E≤p+(B+1+2*E) by omega)
  have k1 := Nat.le_trans (Nat.le_trans q t) (Nat.mul_le_mul_left _ t1)
  rw [Nat.pow_add 3 p,Nat.pow_add 3 p,Nat.mul_left_comm (2^(s-E))] at k1
  exact Nat.not_le_of_lt a.2 (Nat.le_of_mul_le_mul_left k1 (Nat.pow_pos (by decide)))

theorem distancia {H p B s h u v L e w D : Nat} (b : H+2≤p+B)
    (hp : 2≤p) (a : Umbral B (h-u) s) (lv : L+v=s+u)
    (uv : u≤h) (vh : v≤h) (w1 : w≤p+L)
    (e1 : e+L+p≤H+s+3)
    (l : 3^(min w L)≤2^(min w L)*3^e*D) (d : 3^v*D≤3^h)
    (r : 2^(e+w)*3^(p+L-w)≤9*2^(H+s)) : False := by
  have z : D≤3^(h-v) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide) : 0<3^v)
    rw [←Nat.pow_add,Nat.add_sub_of_le vh]
    exact d
  have g := Nat.le_trans l (Nat.mul_le_mul_left _ z)
  rw [Nat.mul_assoc,←Nat.pow_add] at g
  by_cases q : L≤w
  · rw [Nat.min_eq_right q] at g
    obtain ⟨m,t⟩ := a
    have j := Nat.pow_le_pow_right (n:=3) (by decide)
      (show e+(h-v)≤B+1+(h-u) by omega)
    have k := Nat.le_trans g (Nat.mul_le_mul_left _ j)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show s-(h-u)≤L by omega)
    rw [Nat.pow_add 3 _ i,Nat.pow_add 2 _ i,Nat.mul_right_comm] at k
    have v1 := Nat.le_trans k (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) i))
    have z1 := Nat.le_of_mul_le_mul_right v1 (Nat.pow_pos (by decide))
    have d1 := Nat.mul_le_mul_right (3^(h-u)) z1
    rw [←Nat.pow_add,Nat.sub_add_cancel (by omega : h-u≤s),Nat.mul_assoc,←Nat.pow_add,
        show B+1+(h-u)+(h-u)=B+1+2*(h-u) by omega] at d1
    omega
  rw [Nat.min_eq_left (by omega : w≤L)] at g
  have g1 := Nat.mul_le_mul_left (2^e*3^(p+L-w)) g
  rw [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel w1] at g1
  have f := Nat.mul_le_mul_right (3^(e+(h-v))) r
  rw [Nat.pow_add 2 e w] at f
  have y : 2^e*3^(p+L)≤9*2^(H+s)*3^(e+(h-v)) :=
    Nat.le_trans g1 (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) f)
  have y1 := Nat.mul_le_mul_right (3^v) y
  rw [Nat.mul_assoc,←Nat.pow_add,show p+L+v=p+s+u by omega,Nat.mul_assoc (9*2^(H+s)),
      ←Nat.pow_add,show e+(h-v)+v=e+(h-u)+u by omega,Nat.pow_add 3 (p+s),
      Nat.pow_add 3 (e+(h-u)),←Nat.mul_assoc,←Nat.mul_assoc] at y1
  exact coste b (by omega : e≤H+1+(h-u)) a
    (Nat.le_of_mul_le_mul_right y1 (Nat.pow_pos (by decide)))

#print axioms coste
#print axioms reloj
#print axioms distancia
end RamaImpar.Universal
