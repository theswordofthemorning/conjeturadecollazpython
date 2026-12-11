import CigarrasOrdenCola

namespace VicunasPrecisionTernaria

/-- Conocida la separación, quitar el primer dígito ternario recupera el
    residuo del sufijo con un dígito menos. La unidad binaria se ha despejado. -/
theorem retirar_digito (r : ℕ) (x y : ℤ) :
    (3:ℤ)^(r+1) ∣ (1+3*x)-(1+3*y) ↔ (3:ℤ)^r ∣ x-y := by
  rw [pow_succ]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by nlinarith [h]⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by nlinarith [h]⟩

/-- Masa relativa exacta del cilindro observado, antes de tomar logaritmos. -/
theorem densidad_observada (r t : ℕ) (m : ℚ) :
    3^r*m = ((3:ℚ)^r/2^t)^2 * (m/((3:ℚ)^r/4^t)) := by
  have hcuatro : (4:ℚ)^t = ((2:ℚ)^t)^2 := by
    calc
      (4:ℚ)^t = ((2:ℚ)^2)^t := by norm_num
      _ = ((2:ℚ)^t)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [hcuatro]
  field_simp

/-- Si dos probabilidades comparten submedidas próximas, en cualquier
    suceso sólo se pierde la masa restante más el error de aproximación. -/
theorem completar_submedidas (p q u v delta e : ℝ)
    (hu : 0 ≤ p-u) (hp : p-u ≤ delta) (hv : 0 ≤ q-v) (hq : q-v ≤ delta)
    (h : |u-v| ≤ e) : |p-q| ≤ delta+e := by
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1,h.2]

/-- Comparación de los dos relojes al cuadrado, sin redondeo numérico. -/
theorem varianzas_relojes (p a b : ℝ) (hp : p ≠ 0) (hb : b ≠ 0)
    (hd : p*b-a ≠ 0) :
    (a/b)^2 * (p*(1-p)*b^2)/(p*b-a)^3 =
      (a^2*(1-p)/p^2)/(b-a/p)^3 := by
  have h : b-a/p ≠ 0 := by
    intro he
    apply hd
    field_simp at he
    linarith
  field_simp

end VicunasPrecisionTernaria

#print axioms VicunasPrecisionTernaria.retirar_digito
#print axioms VicunasPrecisionTernaria.densidad_observada
#print axioms VicunasPrecisionTernaria.completar_submedidas
#print axioms VicunasPrecisionTernaria.varianzas_relojes
