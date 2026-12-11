import VicunasAditivoMaximo

namespace VicunasMaximoPorGrados
open VicunasAditivoMaximo

theorem impares_append (u v : List Bool) :
    impares (u++v) = impares u + impares v := by
  induction u with
  | nil => simp [impares]
  | cons b u ih =>
    cases b
    · simp [impares,ih]
    · simp [impares,ih]
      omega

theorem ganancia_append (u v : List Bool) :
    ganancia (u++v) = ganancia u * ganancia v := by
  simp [ganancia,impares_append,List.length_append,pow_add,div_mul_div_comm]

theorem prefijo_superviviente (u v : List Bool) (m α : ℚ) (hα : 0 ≤ α)
    (hv : ganancia v ≤ m) (hw : α*m ≤ ganancia (u++v)) :
    α ≤ ganancia u := by
  have hpos : 0 < ganancia v := by unfold ganancia; positivity
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    α*ganancia v ≤ α*m := mul_le_mul_of_nonneg_left hv hα
    _ ≤ ganancia u * ganancia v := by simpa [ganancia_append] using hw

theorem una_fecha (m menor mayor : ℚ) (hm : 0 < m) (h : m < menor)
    (h₂ : 2*menor ≤ mayor) (ht : mayor ≤ 3*m/2) : False := by
  linarith

theorem nuevo_padre (g m : ℚ) (hg : 0 ≤ g) (hm : g ≤ m) (e : ℕ) :
    3*g/(2^(e+1) : ℚ) ≤ 3*m/2 := by
  have he : (1:ℚ) ≤ 2^e := one_le_pow₀ (by norm_num)
  have hp : (0:ℚ) < 2^(e+1) := by positivity
  apply (div_le_iff₀ hp).mpr
  rw [pow_succ]
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (hg.trans hm)]

end VicunasMaximoPorGrados

#print axioms VicunasMaximoPorGrados.ganancia_append
#print axioms VicunasMaximoPorGrados.prefijo_superviviente
#print axioms VicunasMaximoPorGrados.una_fecha
#print axioms VicunasMaximoPorGrados.nuevo_padre
