import Pandas

/-! Núcleo algebraico del balance y presupuesto finito de la prueba escrita. -/

namespace PandasBalance

theorem paso_par (x r : ℚ) : (x / 2) * r = (x * r) / 2 := by ring

theorem paso_impar (x r : ℚ) (hx : 0 < x) :
    ((3*x+1)/2) * (r + 1/x) = ((3+1/x)/2) * (x*r + 1) := by
  field_simp

theorem mayorante_impar (B x u v : ℚ) (hB : 0 < B) (hx : B ≤ x) (hu : 0 ≤ u) (hv : u ≤ v) :
    ((3+1/x)/2) * (u+1) ≤ ((3+1/B)/2) * (v+1) := by
  have hi : 1/x ≤ 1/B := one_div_le_one_div_of_le hB hx
  apply mul_le_mul _ (by linarith : u+1 ≤ v+1) (by linarith) (by positivity)
  linarith

theorem signo (y x r : ℚ) (hy : 0 < y) :
    r + 4/x - 4/y ≤ 0 ↔ y * (r + 4/x) ≤ 4 := by
  rw [sub_nonpos, le_div_iff₀ hy, mul_comm]

theorem deriva_racional : (((3 + 1/1536 : ℚ) * (5/16))^16) < 1/2 := by norm_num

theorem presupuesto (p : ℚ) (hp : p ≤ 54/25) :
    8/1536 + (1 + 4*(1536+1)/(3*1536+1))*(21/1536 + 7/12*p) < 149/50 := by
  linarith

/-- Presupuesto de nodos vivos en cualquier árbol binario con coste superarmónico.
La raíz viva consume una unidad. Las ramas muertas se contabilizan con cero. -/
theorem suma_niveles {masa coste : ℕ → ℝ}
    (hcoste : ∀ k, 0 ≤ coste k) (hpaso : ∀ k, masa k + coste (k+1) ≤ coste k)
    (n : ℕ) : ∑ k ∈ Finset.range n, masa k ≤ coste 0 := by
  have h : ∀ m, (∑ k ∈ Finset.range m, masa k) + coste m ≤ coste 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [hpaso m]
  linarith [h n, hcoste n]

/-- A partir de ρ<2, dos exponentes del mismo factor no caben en [a,2a). -/
theorem exponente_unico (b z a : ℚ) (hb : 2 ≤ b) (hz : 0 < z)
    {u v : ℕ} (hu : a ≤ b^u*z ∧ b^u*z < 2*a)
    (hv : a ≤ b^v*z ∧ b^v*z < 2*a) : u = v := by
  have orden : ∀ i j : ℕ, i < j → 2 * (b^i*z) ≤ b^j*z := by
    intro i j hij
    have hi : b^(i+1) ≤ b^j := pow_le_pow_right₀ (by linarith) hij
    calc
      2 * (b^i*z) ≤ b * (b^i*z) := by gcongr
      _ = b^(i+1)*z := by ring
      _ ≤ b^j*z := by gcongr
  rcases lt_trichotomy u v with h | h | h
  · linarith [orden u v h, hu.1, hv.2]
  · exact h
  · linarith [orden v u h, hv.1, hu.2]

theorem cota_dos :
    (212980089612962398803977043968 : ℚ) / 106578084648071790924328828125 < 2 := by
  norm_num

theorem identidad_trasladada (g x c : ℚ) (hg : 0 < g) :
    g * (x - 2 + ((2*g+c)-2)/g) = g*x+c-2 := by
  field_simp
  ring

theorem carga_de_sufijo (b siguiente futuro : ℝ) (hf : siguiente ≤ futuro)
    (hp : 0 < siguiente - min b siguiente) :
    min b siguiente = b ∧ siguiente - min b siguiente ≤ futuro-b := by
  by_cases h : b ≤ siguiente
  · rw [min_eq_left h]
    exact ⟨rfl, by linarith⟩
  · rw [min_eq_right (by linarith)] at hp
    linarith

theorem margen_minimos :
    (7162886104559726362624 : ℚ)/3928504716476289771255 < 73/40 := by norm_num

theorem clase_mitad (x y m h q : ℕ) (h0 : 2*y ≤ x) (hincr : 2*h ≤ m) :
    2*(y+q*h) ≤ x+q*m := by
  have hm := Nat.mul_le_mul_left q hincr
  nlinarith only [h0, hm]

theorem cinco_mitades (x z B : ℕ) (hx : x < 32*B) (hz : 32*z ≤ x) : z < B := by
  omega

end PandasBalance

#print axioms PandasBalance.paso_par
#print axioms PandasBalance.paso_impar
#print axioms PandasBalance.mayorante_impar
#print axioms PandasBalance.signo
#print axioms PandasBalance.deriva_racional
#print axioms PandasBalance.presupuesto
#print axioms PandasBalance.suma_niveles
#print axioms PandasGao.gao_de_residuo

#print axioms PandasBalance.exponente_unico
#print axioms PandasBalance.cota_dos

#print axioms PandasBalance.identidad_trasladada
#print axioms PandasBalance.carga_de_sufijo
#print axioms PandasBalance.margen_minimos

#print axioms PandasBalance.clase_mitad
#print axioms PandasBalance.cinco_mitades
