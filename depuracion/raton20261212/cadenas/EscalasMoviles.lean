/- Se elige R=3a² para que el plazo de los grupos no crezca más
   deprisa que el de las ventanas disjuntas. -/
import OrdenMovil
namespace Camaleonas.Movil
open Real
variable {n s a R K : ℕ}

theorem escala_radio (hl : n.log2+1≤s) (hp : 82≤s) (ha : 2≤a)
    (hn : n≤s*radio n a s+a*s^2) :
    (n:ℝ) ≤ (60+4*a)*(s:ℝ)^2*alfaGiro^(s/a) := by
  have hd : siguienteAncho (s/2)≤s := by unfold siguienteAncho; omega
  have hw : anchoGiro n a s+2≤(17+a)*s := by
    have hi := Nat.mul_le_mul (show (a+1)/2≤a by omega) hd
    unfold anchoGiro
    rw [add_mul]
    omega
  have hb : (anchoGiro n a s:ℝ)+2≤(17+(a:ℝ))*s := by exact_mod_cast hw
  have hα : 1≤alfaGiro := by linarith [banda_alfa.1]
  have ht := one_le_pow₀ hα (n:=s/a)
  have hu : (radio n a s:ℝ)≤3*((anchoGiro n a s:ℝ)+2)*alfaGiro^(s/a)+1 := by
    unfold radio
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hv : (radio n a s:ℝ)≤(52+3*a)*s*alfaGiro^(s/a) := by
    have hy : (1:ℝ)≤s := by exact_mod_cast (show 1≤s by omega)
    have hi := mul_le_mul_of_nonneg_right hb (zero_le_one.trans ht)
    have hz := one_le_mul_of_one_le_of_one_le hy ht
    linarith only [hu,hi,hz]
  have hk : (n:ℝ)≤s*(radio n a s:ℝ)+(a:ℝ)*s^2 := by exact_mod_cast hn
  have hi := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) s)
  have hz := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤(a:ℝ)*s^2)
  have hm := mul_nonneg (sq_nonneg (s:ℝ)) (zero_le_one.trans ht)
  linarith only [hk,hi,hz,hm]

theorem escala_exponente (ha : 2≤a) (s : ℕ) :
    (3:ℝ)^(a*s/(3*a^2)+1) ≤ 3*alfaGiro^(s/a) := by
  let k := a*s/(3*a^2)
  have hu : 0<a := by omega
  have hi : 3*k≤s/a := by
    apply (Nat.le_div_iff_mul_le hu).mpr
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [show a*(3*k*a)=3*a^2*k by ring]
    exact Nat.mul_div_le _ _
  have ht : (3:ℝ)≤alfaGiro^3 :=
    le_trans (by norm_num : (3:ℝ)≤(3/2)^3)
      (pow_le_pow_left₀ (by norm_num) banda_alfa.1 _)
  rw [pow_succ']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hv := pow_le_pow_left₀ (by norm_num) ht k
  rw [←pow_mul] at hv
  exact hv.trans (pow_le_pow_right₀ (by linarith [banda_alfa.1]) hi)

theorem escala_grupos (hp : 82≤s) (ha : 2≤a) (hk : R=3*a^2)
    (hn : n≤3^(a*s/R+1)*(15*s+margen (s^2) R K)) :
    (n:ℝ)≤3*(15+(margen 1 R K:ℝ))*s^2*alfaGiro^(s/a) := by
  have hw : 15*s+margen (s^2) R K≤(15+margen 1 R K)*s^2 := by
    have hi : 1≤s^2 := by nlinarith
    have hu : s≤s^2 := by nlinarith
    have h1 := Nat.le_mul_of_pos_right (K.log2+1+3*R) hi
    unfold margen ancho
    nlinarith only [h1,hu]
  have hl : ((3:ℝ)^(a*s/R+1)) ≤ 3*alfaGiro^(s/a) := by rw [hk]; exact escala_exponente ha s
  have ht : (n:ℝ)≤3^(a*s/R+1)*((15+(margen 1 R K:ℝ))*s^2) := by
    exact_mod_cast hn.trans (Nat.mul_le_mul_left _ hw)
  apply ht.trans
  apply le_trans (mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ)≤(15+(margen 1 R K:ℝ))*s^2))
  exact le_of_eq (by ring)

#print axioms escala_radio
#print axioms escala_grupos
end Camaleonas.Movil
