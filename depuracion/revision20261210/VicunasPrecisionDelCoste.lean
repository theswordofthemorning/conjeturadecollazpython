import VicunasMenores

namespace VicunasPrecisionDelCoste

theorem resto (t : ℕ) : 2^t % 3 ≠ 0 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

/-- Al gastar dos o más trits, el denominador no es el de ninguna de las tres visitas. -/
theorem sin_visita_corta (t k : ℕ) :
    2^t ≠ 3^(k+2) ∧ 3*2^t ≠ 4*3^(k+2) ∧ 2^t ≠ 2*3^(k+2) := by
  have ht := resto t
  rw [pow_add]
  norm_num
  omega

end VicunasPrecisionDelCoste

#print axioms VicunasPrecisionDelCoste.resto
#print axioms VicunasPrecisionDelCoste.sin_visita_corta
