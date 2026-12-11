import CigarrasOrdenCola

namespace VicunasDesfaseFusion

theorem coordenadas (p q u v e d : ℤ) (h : u*q-p*v = 1) :
    (u*d-v*e)*q+(q*e-p*d)*v = d ∧ (u*d-v*e)*p+(q*e-p*d)*u = e := by
  constructor
  · nlinarith only [congrArg (fun t : ℤ => t*d) h]
  · nlinarith only [congrArg (fun t : ℤ => t*e) h]

theorem signos (i j q v d : ℤ) (hq : 0 < q) (hv : 0 < v) (hd : 0 < d)
    (hc : d < q+v) (he : i*q+j*v = d) : (1 ≤ i ∧ j ≤ 0) ∨ (i ≤ 0 ∧ 1 ≤ j) := by
  by_cases hi : 1 ≤ i
  · left
    refine ⟨hi, ?_⟩
    by_contra! hn
    have hj : 1 ≤ j := by omega
    nlinarith only [he, hc, mul_le_mul_of_nonneg_right hi hq.le,
      mul_le_mul_of_nonneg_right hj hv.le]
  · right
    have hi' : i ≤ 0 := by omega
    refine ⟨hi', ?_⟩
    by_contra! hn
    have hj : j ≤ 0 := by omega
    nlinarith only [he, hd, mul_nonpos_of_nonpos_of_nonneg hi' hq.le,
      mul_nonpos_of_nonpos_of_nonneg hj hv.le]

theorem errores (i j x z b : ℚ) (hb : 0 < b) (hx : b ≤ x) (hz : z ≤ -b)
    (hs : (1 ≤ i ∧ j ≤ 0) ∨ (i ≤ 0 ∧ 1 ≤ j)) :
    b ≤ i*x+j*z ∨ i*x+j*z ≤ -b := by
  rcases hs with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · left
    nlinarith only [hx, mul_le_mul_of_nonneg_right hi (le_trans hb.le hx),
      mul_nonneg_of_nonpos_of_nonpos hj (show z ≤ 0 by linarith)]
  · right
    nlinarith only [hz, mul_nonpos_of_nonpos_of_nonneg hi (le_trans hb.le hx),
      mul_le_mul_of_nonpos_right hj (show z ≤ 0 by linarith)]

/-- Todas las semillas con el mismo reloj y peso caen en un intervalo corto. -/
theorem longitud (m r w : ℚ) (hm : 0 < m) (hr : 0 ≤ r) (hc : r ≤ m)
    (hp : (3*m-r)*w ≤ 3*m^2) : w-m ≤ r/2 := by
  have hd : 0 < 3*m-r := by linarith
  by_contra! h
  have h₁ := mul_lt_mul_of_pos_left h hd
  nlinarith only [hp, h₁, mul_nonneg hr (sub_nonneg.mpr hc)]

/-- Una ganancia máxima separada de dos coloca el origen por encima de y/2. -/
theorem umbral_dos (y a m g s : ℚ) (hy : 0 ≤ y) (hm : 0 < m)
    (hsep : m*(1+g) ≤ 2) (hc : 2*s < 3*y*g) (ha : y/m-s/3 ≤ a) :
    y/2 < a := by
  have h := mul_le_mul_of_nonneg_left hsep hy
  have h' : y*(1+g)/2 ≤ y/m := (le_div_iff₀ hm).mpr (by nlinarith only [h])
  nlinarith only [h', hc, ha]

end VicunasDesfaseFusion

#print axioms VicunasDesfaseFusion.coordenadas
#print axioms VicunasDesfaseFusion.signos
#print axioms VicunasDesfaseFusion.errores
#print axioms VicunasDesfaseFusion.longitud

#print axioms VicunasDesfaseFusion.umbral_dos
