import CigarrasOrdenCola

namespace VicunasGananciaMaxima

/-- Defecto cuadrático al escoger la mejor rama y admitir también la palabra vacía. -/
theorem defecto_cuadratico (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (max 1 (max a b))^2 - (a^2+b^2) =
      max 0 (1-(max a b)^2) - (min a b)^2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    rcases le_total 1 b with h₁ | h₁
    · rw [max_eq_right h₁, max_eq_left (by nlinarith [sq_nonneg (b-1)] : 1-b^2 ≤ 0)]
      ring
    · rw [max_eq_left h₁, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ 1+b)] : 0 ≤ 1-b^2)]
      ring
  · rw [max_eq_left h, min_eq_right h]
    rcases le_total 1 a with h₁ | h₁
    · rw [max_eq_right h₁, max_eq_left (by nlinarith [sq_nonneg (a-1)] : 1-a^2 ≤ 0)]
      ring
    · rw [max_eq_left h₁, max_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ 1+a)] : 0 ≤ 1-a^2)]
      ring

/-- La masa de la bola legal por la ganancia al cuadrado es la
    probabilidad de la palabra bajo el sesgo tres cuartos. -/
theorem masa_palabra (s e : ℕ) :
    (1/3:ℚ)^s * ((3:ℚ)^s / 2^(s+e))^2 = (3/4:ℚ)^s * (1/4:ℚ)^e := by
  have h : (3:ℚ)^s / 2^(s+e) = (3/2:ℚ)^s * (1/2:ℚ)^e := by
    rw [pow_add, div_pow, div_pow, one_pow]
    ring
  have conmutar (x : ℚ) (n : ℕ) : (x^n)^2=(x^2)^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [h,mul_pow,conmutar,conmutar,← mul_assoc,← mul_pow]
  norm_num

theorem margen_incremento_diez :
    (11489579:ℚ)/63700992 <
      (69/100)*((11/43)+(11/43)^3/3+(11/43)^5/5) := by norm_num

end VicunasGananciaMaxima

#print axioms VicunasGananciaMaxima.defecto_cuadratico
#print axioms VicunasGananciaMaxima.masa_palabra
#print axioms VicunasGananciaMaxima.margen_incremento_diez
