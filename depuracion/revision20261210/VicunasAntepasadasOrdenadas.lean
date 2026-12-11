import CigarrasOrdenCola

namespace VicunasAntepasadasOrdenadas

/-- Si la menor preimagen domina el presupuesto, la pendiente de todo camino
    recupera al menos dos tercios de la razón física. -/
theorem pendiente_fisica (y n a g s : ℚ) (ha : 0 < a) (hy : 0 ≤ y)
    (hs : s ≤ a) (aditivo : 3*a*(y-g*n) ≤ s*y) : 2*y ≤ 3*g*n := by
  have h := aditivo.trans (mul_le_mul_of_nonneg_right hs hy)
  by_contra! falso
  nlinarith [mul_pos ha (sub_pos.mpr falso)]

theorem fraccion_del_maximo (y g n m f a : ℚ) (hg : 0 ≤ g)
    (hmin : m*a ≤ y) (hn : n ≤ f*a) (hx : 2*y ≤ 3*g*n)
    (ha : 0 < a) : 2*m ≤ 3*g*f := by
  have h₁ := mul_le_mul_of_nonneg_left hn (show 0≤3*g by positivity)
  by_contra! falso
  nlinarith [mul_pos ha (sub_pos.mpr falso)]

theorem baja_de_octava (x u g z : ℚ) (hu : x ≤ u) (hg : 0 ≤ g)
    (hgan : g ≤ 1/4) (hx : 0 ≤ u) (hz : z ≤ u/4) : g*x+z ≤ u/2 := by
  have h₁ := mul_le_mul_of_nonneg_left hu hg
  have h₂ := mul_le_mul_of_nonneg_right hgan hx
  linarith

/-- El extremo inferior se calcula con el máximo de la raíz entera. -/
theorem intervalo (y n g m s : ℚ) (hm : 0 < m) (hn : 0 ≤ n) (hg : g ≤ m)
    (had : 3*(y-g*n) ≤ s*m) : y/m-s/3 ≤ n := by
  have hp := mul_le_mul_of_nonneg_right hg hn
  have hu : y/m ≤ n+s/3 := (div_le_iff₀ hm).mpr (by nlinarith)
  linarith

theorem coste_mayor (m s g p a z d : ℚ) (hp : 0 < p) (ha : 0 ≤ a) (hd : 0 < d)
    (hgan : g*(1+d) ≤ p) (hori : a ≤ m) (had : z ≤ g*a+s*p/3)
    (hpre : p*m < z) (hcorte : s*(1+d) ≤ 3*m*d) : False := by
  have h₁ := mul_le_mul_of_nonneg_right hgan ha
  have h₂ := mul_le_mul_of_nonneg_left hori (le_of_lt hp)
  have h₃ := mul_le_mul_of_nonneg_right had (show 0≤1+d by linarith)
  have h₄ := mul_lt_mul_of_pos_right hpre (show 0<1+d by linarith)
  have h₅ := mul_le_mul_of_nonneg_right hcorte (le_of_lt hp)
  nlinarith

end VicunasAntepasadasOrdenadas

#print axioms VicunasAntepasadasOrdenadas.pendiente_fisica
#print axioms VicunasAntepasadasOrdenadas.fraccion_del_maximo
#print axioms VicunasAntepasadasOrdenadas.baja_de_octava

#print axioms VicunasAntepasadasOrdenadas.intervalo
#print axioms VicunasAntepasadasOrdenadas.coste_mayor
