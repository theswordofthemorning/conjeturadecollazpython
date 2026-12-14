/- Contracción del producto de normas. C recoge el factor polinómico.
   A es el producto de las normas sin elevar a una potencia. -/
import ValoracionesMuestra
namespace Camaleonas.Subespacios
open Salidas TresUnos
variable {n b d p t x e k u : ℕ} {A C : ℚ}

theorem coste_total (hc : 0≤C) (he : e≤p) (hk : k≤2*b)
    (h : A*2^(p+e)≤C*2^k*3^e) :
    A*4^p≤C*2^(2*b)*3^p := by
  have hb := mul_le_mul_of_nonneg_right h (show (0:ℚ)≤2^(p-e) by positivity)
  have hh : (2:ℚ)^(p+e)*2^(p-e)=4^p := by
    rw [←pow_add,show p+e+(p-e)=2*p by omega,pow_mul]; norm_num
  rw [mul_assoc A,hh,mul_assoc (C*2^k)] at hb
  have hw : (3:ℚ)^e*2^(p-e)≤3^p := by
    calc
      _ ≤ (3:ℚ)^e*3^(p-e) := by gcongr; norm_num
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le he]
  exact hb.trans (by gcongr; norm_num)

theorem contraccion (hn : 16*b≤n) (hd : 16*d≤n) (ht : n<t+d)
    (hx : 0<x) (hb : x<2^b) (ha : 0≤A) (hu : C^160≤2^n)
    (h : A*4^(peso t x)≤C*2^(2*b)*3^(peso t x)) :
    A^160*2^(5*n)≤1 := by
  let p := peso t x
  have hw : t<b+2*p := peso_positivo hx hb t
  have hr : (3:ℚ)^(p*160)*2^(64*p) ≤ 4^(p*160) := by
    rw [show p*160=5*(32*p) by omega,show 64*p=2*(32*p) by omega,
      pow_mul (3:ℚ) 5,pow_mul (2:ℚ) 2,pow_mul (4:ℚ) 5,←mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs : (A*4^p)^160 ≤ (C*2^(2*b)*3^p)^160 :=
    pow_le_pow_left₀ (by positivity) h _
  rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul] at hs
  apply le_of_mul_le_mul_right _ (show (0:ℚ)<4^(p*160) by positivity)
  rw [one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [mul_comm _ ((3:ℚ)^(p*160)),mul_assoc,mul_assoc,←pow_add]
  refine le_trans ?_ hr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms coste_total
#print axioms contraccion
end Camaleonas.Subespacios
