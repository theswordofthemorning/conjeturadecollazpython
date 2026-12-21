import Rastros

/- Un mínimo no admite en sus destinos una palabra con exceso de
   impares respecto de la pendiente permitida. La longitud del
   visitante se compara con la del origen, sin fecha máxima. -/
namespace AlturaInversa
open Salidas Reinicios Letras Raices QuinceMenos Precio
variable {j l h p u x y : ℕ}
set_option exponentiation.threshold 150000
set_option maxHeartbeats 2500000

theorem margen_largo :
    3^4961 * (B+1)^(18*7863) < 2^7863 * B^(18*7863) := by decide +kernel

theorem separar (a : 0<h)
    (q : 2^h*B^(18*h) ≤ 3^u*(B+1)^(18*h)) : umbral h ≤ u := by
  unfold umbral
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by decide)]
  by_contra! m
  have b := Nat.pow_le_pow_left q 7863
  have c := Nat.pow_lt_pow_left margen_largo a.ne'
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    Nat.mul_comm h 7863,show 18*h*7863=18*7863*h by ring] at b
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at c
  exact b.not_gt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (show 0<3 by decide) m)).trans_lt c)

theorem extender (r : j≤18*h) (a : 0<h)
    (q : 2^h*B^j ≤ 3^u*(B+1)^j) : umbral h ≤ u := by
  obtain ⟨k,b⟩ := Nat.exists_eq_add_of_le r
  apply separar a
  rw [b,pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul q (Nat.pow_le_pow_left (by omega) _)


theorem precio_del_socio (a : 1<x) (hm : Minimo x) (b : 0<y)
    (q : iterar l y=iterar j x) (r : l≤j) :
    3^peso l y*(2^(j-l)*B^j) ≤ 3^peso j x*(B+1)^j := by
  have g := hm.2 y b (encuentro q.symm)
  have t := le_trans (Nat.mul_le_mul_left (3^peso l y) g) (inferior l y)
  rw [q] at t
  have c := precio_minimo a hm j
  apply Nat.le_of_mul_le_mul_right _ hm.1
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^l)
  calc
    _ = (2*B)^j*(3^peso l y*x) := by
      rw [mul_pow,show (2:ℕ)^j=2^l*2^(j-l) by rw [←pow_add,Nat.add_sub_of_le r]]
      ring
    _ ≤ (2*B)^j*(2^l*iterar j x) := Nat.mul_le_mul_left _ t
    _ = 2^l*((2*B)^j*iterar j x) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ c

theorem diferencia (hj : 0<j) (largo : 18*l≤17*j)
    (a : 1<x) (hm : Minimo x) (b : 0<y)
    (q : iterar l y=iterar j x) :
    peso l y + umbral (j-l) ≤ peso j x := by
  have r : l<j := by omega
  have t := precio_del_socio a hm b q r.le
  have f : peso j x ≤ peso l y+(peso j x-peso l y) := by omega
  have m := Nat.mul_le_mul_right ((B+1)^j) (Nat.pow_le_pow_right (by decide : 0<3) f)
  rw [pow_add,mul_assoc] at m
  have s := Nat.le_of_mul_le_mul_left (le_trans t m) (by positivity)
  have w := extender (j:=j) (by omega) (by omega) s
  have p : 0 < umbral (j-l) := by unfold umbral;omega
  omega

#print axioms precio_del_socio
#print axioms diferencia
#print axioms margen_largo
#print axioms separar
#print axioms extender
end AlturaInversa
