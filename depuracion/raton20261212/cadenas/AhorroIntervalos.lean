/- El coste en 3 sólo depende de la suma D de las longitudes omitidas.
   Las potencias son racionales y las constantes son exactas. -/
import AhorroSubespacios
namespace Camaleonas.Intervalos
open Salidas Subespacios TresUnos
variable {n t b D x p f m e : ℕ} {C A Z : ℚ}

theorem ahorro (hb : 16*b≤n) (hd : 32*D≤n) (ht : 127*n≤128*t)
    (hx : 0<x) (hu : x<2^b) (ha : 0≤A) (_hc : 0≤C) (hv : C^640≤2^n)
    (h : A*4^(peso t x)≤C*2^(2*b)*3^D*3^(peso t x)) :
    A^640*2^(5*n)≤1 := by
  let p := peso t x
  have hw : t<b+2*p := peso_positivo hx hu t
  have hr : (3:ℚ)^(p*640)*2^(256*p) ≤ 4^(p*640) := by
    rw [show p*640=5*(128*p) by omega,show 256*p=2*(128*p) by omega,
      pow_mul (3:ℚ) 5,pow_mul (2:ℚ) 2,pow_mul (4:ℚ) 5,←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hy : (3:ℚ)^(D*640)≤2^(1024*D) := by
    rw [show D*640=5*(128*D) by omega,show 1024*D=8*(128*D) by omega,
      pow_mul (3:ℚ) 5,pow_mul (2:ℚ) 8]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs : (A*4^p)^640 ≤ (C*2^(2*b)*3^D*3^p)^640 :=
    pow_le_pow_left₀ (by positivity) h _
  rw [mul_pow,mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at hs
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<4^(p*640) by positivity)
  rw [one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [mul_comm _ ((3:ℚ)^(p*640)),mul_assoc]
  refine le_trans ?_ hr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (2:ℚ)^n*2^(2*b*640)*2^(1024*D)*2^(5*n) := by gcongr
    _ ≤ (2:ℚ)^(256*p) := by
      rw [←pow_add,←pow_add,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem ampliar (hf : 1≤f) (he : 2048*m*e≤f) (ha : 0≤A)
    (hs : A^640*2^(5*n)≤1) (hz : 0≤Z) (hu : Z≤A^f*(2^(6*n))^(m*e)) :
    Z^1280*2^(6*n)≤1 := by
  have hv : 6*n*(m*e*1280)+6*n≤5*n*(2*f) := by
    have hd := Nat.mul_le_mul_left n he
    have hl := Nat.mul_le_mul_left n hf
    nlinarith
  have ht : (A^640*2^(5*n))^(2*f)≤1 := pow_le_one₀ (by positivity) hs
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hz hu 1280) (by positivity)) ?_
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_assoc,←pow_add]
  rw [mul_pow,←pow_mul,←pow_mul,show 640*(2*f)=f*1280 by omega] at ht
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hv) (by positivity)) ht

#print axioms ahorro
#print axioms ampliar
end Camaleonas.Intervalos
