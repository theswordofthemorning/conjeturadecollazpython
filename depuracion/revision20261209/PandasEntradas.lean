import Pandas

namespace PandasEntradas

/-- Al aplanar el potencial por encima del corte, el coste trasladado de un
bloque iniciado debajo sólo puede disminuir. p y q son potenciales de extremos. -/
theorem potencial_recortado (a p q c : ℝ) (hp : c ≤ p) :
    a + max (p-c) 0 - max (q-c) 0 ≤ a+p-q := by
  rw [max_eq_left (by linarith : 0 ≤ p-c)]
  linarith [le_max_left (q-c) (0 : ℝ)]

/-- Un paso impar sólo paga un descuento adicional si su coste lo permite. -/
theorem descuento (a u d : ℝ) (hu : u ≤ a-d) :
    u ≤ max (a-d) 0 := le_trans hu (le_max_left _ _)

/-- Identidad del defecto para un bloque impar inverso con factor 2^k. -/
theorem paso_inverso (z D A y x b : ℚ) (hb : 0 < b) (h : A*y = z-D)
    (hx : 3*x=b*y-1) :
    (3*A/b)*x = z-(D + A/b) := by
  field_simp
  nlinarith [congrArg (fun t : ℚ => A*t) hx, congrArg (fun t : ℚ => b*t) h]

/-- Si el defecto aumenta como máximo z/4096, el margen certificado en el
sufijo basta para mantener el producto final estrictamente por debajo de 4/3. -/
theorem extension (z d e : ℚ) (hz : 0 < z)
    (hm : (z-d)/z-3/4 > 1/4096) (hc : e ≤ z/4096) :
    z/(z-(d+e)) < 4/3 := by
  have h : (3/4+1/4096 : ℚ)*z < z-d := by
    apply (lt_div_iff₀ hz).mp
    linarith
  have hden : 0 < z-(d+e) := by linarith
  apply (div_lt_iff₀ hden).mpr
  linarith

theorem cola_geometrica (q : ℕ) :
    (((3/4 : ℚ)^17)^q) ≤ (((1/2 : ℚ)^7)^q) := by
  exact pow_le_pow_left₀ (by positivity) (by norm_num) q

theorem margen_paquetes :
    14000000000+12 ≤ 7*((2^35 : ℕ)/17) := by decide

end PandasEntradas

#print axioms PandasEntradas.potencial_recortado
#print axioms PandasEntradas.descuento
#print axioms PandasEntradas.paso_inverso
#print axioms PandasEntradas.extension
#print axioms PandasEntradas.cola_geometrica
#print axioms PandasEntradas.margen_paquetes
