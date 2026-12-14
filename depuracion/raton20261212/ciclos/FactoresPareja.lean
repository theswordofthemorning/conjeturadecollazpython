/- Comparar el factor real con la tabla entera. En el último grupo
   g=128 se cubren todos los h≥128 sin descuento por el segundo tramo. -/
import PesoVentana
namespace Camaleonas
open Salidas TresUnos Real

variable {P h p q d i k g : ℕ}

theorem escala_pos (hg : 0<g) : 0<escalaPeso g := by unfold escalaPeso; omega

theorem factor_no_neg (h p : ℕ) : 0≤factorVentana h p := zero_le_one.trans (factor_ge _ _)

theorem factor_max (hh : 0<h) (hp : p≤h) (g : ℕ) :
    factorVentana h p*escalaPeso g ≤ (maximoPeso g:ℝ) := by
  have hw : factorVentana h p ≤ 317/200 := by
    apply max_le (by norm_num)
    rw [div_le_iff₀ (by positivity : (0:ℝ)<200*h)]
    linarith [show (p:ℝ)≤h by exact_mod_cast hp]
  have := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) (escalaPeso g))
  unfold escalaPeso maximoPeso at *
  push_cast at *
  linarith

theorem factor_directo (hh : 0<h) (hp : p≤q) :
    factorVentana h p*escalaPeso h ≤ (razonPeso h q:ℝ) := by
  unfold factorVentana razonPeso escalaPeso
  push_cast
  rw [max_mul_of_nonneg _ _ (by positivity : (0:ℝ)≤200*h),one_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact max_le_max le_rfl (by exact_mod_cast Nat.mul_le_mul_left 317 hp)

theorem factor_tope (hh : 0<h) (hp : p≤h) (hd : p≤631*h/1000+d) :
    factorVentana h p*escalaPeso (min h 128) ≤ (topePeso (min h 128) d:ℝ) := by
  unfold topePeso
  rw [Nat.cast_min]
  refine le_min (factor_max hh hp _) ?_
  by_cases hl : h<128
  · rw [min_eq_left hl.le,basePeso,if_pos hl]
    exact factor_directo hh hd
  rw [min_eq_right (by omega : 128≤h),basePeso,if_neg (by decide)]
  have ha : 128*p≤(81+d)*h := by
    have ht := Nat.mul_le_mul_left d (by omega : 128≤h)
    rw [add_mul]
    omega
  have hb : 128*(p:ℝ)≤(81+d)*h := by exact_mod_cast ha
  have ht : factorVentana h p ≤ (razonPeso 128 (81+d):ℝ)/escalaPeso 128 := by
    apply max_le
    · rw [le_div_iff₀ (by exact_mod_cast (show 0<escalaPeso 128 by decide) :
        (0:ℝ)<escalaPeso 128),one_mul]
      exact_mod_cast (le_max_left _ (317*(81+d)) : escalaPeso 128≤razonPeso 128 (81+d))
    unfold razonPeso escalaPeso
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu := mul_le_mul_of_nonneg_right (le_max_right (25600:ℝ) (317*(81+d)))
      (show (0:ℝ)≤200*h by positivity)
    linarith
  exact (le_div_iff₀ (by exact_mod_cast (show 0<escalaPeso 128 by decide) :
    (0:ℝ)<escalaPeso 128)).mp ht

theorem factor_segundo (hh : 0<h) (hp : p<h) :
    factorVentana h p*escalaPeso (min h 128) ≤ (segundoPeso (min h 128):ℝ) := by
  by_cases hl : h<128
  · rw [min_eq_left hl.le,segundoPeso,if_pos hl]
    exact factor_directo hh (by omega)
  rw [min_eq_right (by omega : 128≤h),segundoPeso,if_neg (by decide)]
  exact factor_max hh hp.le _

theorem factor_pareja (hh : 0<h) (hp : p≤h) (hq : q≤h) (hne : p≠q)
    (ha : p≤631*h/1000+radioPeso P i) (hb : q≤631*h/1000+radioPeso P (i+1)) :
    (factorVentana h p*escalaPeso (min h 128))*(factorVentana h q*escalaPeso (min h 128)) ≤
      (parejaPeso P (min h 128) i:ℝ) := by
  have pos (u : ℕ) : 0≤factorVentana h u*escalaPeso (min h 128) :=
    mul_nonneg (factor_no_neg h u) (Nat.cast_nonneg _)
  unfold parejaPeso
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul]
  apply le_min
  · exact mul_le_mul (factor_tope hh hp ha) (factor_tope hh hq hb) (pos q) (Nat.cast_nonneg _)
  by_cases hq' : q<h
  · exact mul_le_mul (factor_max hh hp _) (factor_segundo hh hq') (pos q) (Nat.cast_nonneg _)
  rw [mul_comm]
  exact mul_le_mul (factor_max hh hq _) (factor_segundo hh (by omega)) (pos p) (Nat.cast_nonneg _)

theorem redondear_precio (hg : 0<g) (k : ℕ) :
    1000*(escalaPeso g*escalaPeso g)+1000*primeraPeso P g (2*P-2*(k+1))*escalaPeso g+
    parejaPeso P g (2*P-2*(k+1))*precioParejas P g k ≤
    precioParejas P g (k+1)*(escalaPeso g*escalaPeso g) := by
  have hd := escala_pos hg
  have aux (a b : ℕ) (hb : 0<b) : a≤(a+(b-1))/b*b := by
    have ht := Nat.mod_add_div (a+(b-1)) b
    have hu := Nat.mod_lt (a+(b-1)) hb
    rw [mul_comm b] at ht
    omega
  rw [precioParejas]
  rw [add_mul,add_assoc]
  exact Nat.add_le_add_left (aux _ _ (Nat.mul_pos hd hd)) _

#print axioms factor_tope
#print axioms factor_pareja
#print axioms redondear_precio
end Camaleonas
