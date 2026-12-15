/- El coste de la pendiente se compara con las dos cotas de distancia. -/
import RigidezSalida
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2000000

theorem cambiar {a b c d : Nat} (i : c≤a) (e : a+b=c+d) :
    2^a*3^b ≤ 2^c*3^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le i
  rw [show d=k+b by omega, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))

theorem escala {h n : Nat} (g : 3*h+11≤n) : 72*2^n*3^h < 3^n := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le g
  have m : 24^h*2^b ≤ 27^h*3^b :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have p : 0<27^h*3^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have u := Nat.mul_le_mul_left (72*2^11) m
  have v := Nat.mul_lt_mul_of_pos_right (by decide : 72*2^11 < 3^11) p
  have w := Nat.lt_of_le_of_lt u v
  rw [show (24:Nat)=2^3*3 by decide, Nat.mul_pow, ←Nat.pow_mul,
      show (27:Nat)=3^3 by decide, ←Nat.pow_mul] at w
  simp only [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le w (Nat.le_of_eq (by ac_rfl)))

theorem domina {h s e p u : Nat} (hp : 13≤p) (he : e≤h+6) (hs : 4*h+17≤s) :
    9*2^(16+s)*3^(e+h) < 2^(p+e)*3^(s+u) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show e≤s by omega)
  have a := escala (h:=h) (n:=n) (by omega)
  have m := Nat.mul_lt_mul_of_pos_left a
    (show 0<2^(13+e)*3^e from Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
  have u1 : 9*2^(16+(e+n))*3^(e+h)<2^(13+e)*3^(e+n) := by
    rw [show 16+(e+n)=13+e+3+n by omega,Nat.pow_add 2 _ n,Nat.pow_add 2 _ 3,
        Nat.pow_add 3 e h,Nat.pow_add 3 e n,show (72:Nat)=9*2^3 by decide] at *
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le m (Nat.le_of_eq (by ac_rfl)))
  exact Nat.lt_of_lt_of_le u1 (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem dominaPares {h s e p u : Nat} (hp : 13≤p)
    (he : e≤h-u+6) (hs : 4*(h-u)+17≤s) :
    9*2^(16+s)*3^(e+h) < 2^(p+e)*3^(s+u) := by
  have a := domina (u:=0) hp he hs
  rw [Nat.add_zero s] at a
  have b := Nat.mul_lt_mul_of_pos_right a (show 0<3^u from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,←Nat.pow_add,Nat.mul_assoc (2^(p+e)),←Nat.pow_add] at b
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) (show e+h≤e+(h-u)+u by omega))) b

theorem incompatible {p L s h u v j w c e D : Nat}
    (hp : 13≤p) (hs : 4*(h-u)+17≤s) (lv : L+v=s+u)
    (jc : j=e+w) (w1 : w≤p+L) (cw : c≤L) (wc : w≤p+c) (he : e≤h-u+6)
    (a : 3^c ≤ 2^c*3^e*D) (b : 3^v*D ≤ 3^h)
    (t : 2^j*3^(p+L-w) ≤ 9*2^(16+s)) : False := by
  have m := Nat.mul_le_mul_left (2^(p+e)*3^(L-c+v)) a
  have n := cambiar (a:=p+e+c) (b:=L-c+e) (c:=j) (d:=p+L-w+e) (by omega) (by omega)
  have t1 := Nat.mul_le_mul_right (3^e) t
  rw [Nat.mul_assoc (2^j), ← Nat.pow_add] at t1
  have l := Nat.mul_le_mul (Nat.le_trans n t1) b
  apply Nat.not_le_of_lt (dominaPares (u:=u) hp he hs)
  rw [Nat.mul_assoc,← Nat.pow_add,show L-c+v+c=s+u by omega] at m
  apply Nat.le_trans m
  rw [Nat.pow_add _ (p+e) c,Nat.pow_add _ (L-c) e] at l
  rw [Nat.pow_add _ (L-c) v,Nat.pow_add _ e h]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans l (Nat.le_of_eq (by ac_rfl)))

#print axioms cambiar
#print axioms escala
#print axioms domina
#print axioms incompatible
end RamaImpar
