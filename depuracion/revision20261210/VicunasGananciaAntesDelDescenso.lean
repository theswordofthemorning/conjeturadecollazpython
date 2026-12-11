import CigarrasOrdenCola

namespace VicunasGananciaAntesDelDescenso

/-- Desigualdad de Bernoulli en la forma usada con x=1/(3a). -/
theorem producto (x : ℚ) (hx : 0 ≤ x) (r : ℕ) :
    (1 - (r : ℚ)*x) * (1+x)^r ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, pow_succ]
    have h₁ : 0 ≤ ((r : ℚ)+1)*x^2*(1+x)^r := by positivity
    nlinarith only [ih, h₁]

/-- Una ganancia mayor, con suelo físico y margen g, limita el origen menor. -/
theorem corte (a s g v : ℚ) (ha : 0 < a) (hs : s < 3*a)
    (hv : (1+g)*a < v) (hprod : (3*a-s)*v ≤ 3*a^2) :
    3*a*g < s*(1+g) := by
  have h := mul_lt_mul_of_pos_left hv (sub_pos.mpr hs)
  by_contra! hneg
  have h' := mul_le_mul_of_nonneg_left hneg ha.le
  nlinarith only [h, hprod, h']

/-- Comparador alternativo entre los aditivos normalizados de dos orígenes. -/
theorem comparador (a b ca cb da db : ℚ) (ha : 0 < da) (hb : 0 < db) :
    b+cb/db < a+ca/da ↔ ((b-a)*da)*db+cb*da < ca*db := by
  constructor
  · intro h
    have h₁ := mul_lt_mul_of_pos_right h (mul_pos ha hb)
    field_simp at h₁
    nlinarith only [h₁]
  · intro h
    apply (mul_lt_mul_iff_left₀ (mul_pos ha hb)).mp
    field_simp
    nlinarith only [h]

end VicunasGananciaAntesDelDescenso

#print axioms VicunasGananciaAntesDelDescenso.producto
#print axioms VicunasGananciaAntesDelDescenso.corte
#print axioms VicunasGananciaAntesDelDescenso.comparador
