import MargenDeRachas

namespace MargenDeRachas
open Real Finset
noncomputable section

theorem cuenta (n : ℕ) (m : ℝ) (s v : ℕ → ℝ) (hm : 100000 ≤ m)
    (hn : n ≤ 24) (h0 : s 0 = m) (hf : s n ≤ m/100)
    (paso : ∀ i < n, √(m * s (i+1)) ≤ 0.91 * √(m * s i))
    (valor : ∀ i < n,
      6/5 * (s i - s (i+1)) - 0.0065*√(m * s i) - 1/4 ≤ v i) :
    1.115 * m ≤ ∑ i ∈ range n, v i := by
  let F (i : ℕ) := 6/5*s i - (13/180)*√(m*s i)
  have c : ∑ i ∈ range n, (F i - F (i+1)) ≤ ∑ i ∈ range n, (v i + 1/4) := by
    apply sum_le_sum
    intro i hi
    unfold F
    have h := mem_range.mp hi
    linarith only [paso i h, valor i h]
  rw [sum_range_sub',sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at c
  have h' : 0 ≤ m := by linarith
  have k : (n : ℝ) ≤ 24 := by exact_mod_cast hn
  unfold F at c
  rw [h0, ← pow_two, Real.sqrt_sq h'] at c
  linarith only [hm,k,hf,c,Real.sqrt_nonneg (m * s n)]

theorem veces : (0.825 : ℝ)^24 < 0.01 := by norm_num

theorem margen {L P m p w : ℝ}
    (hl : 1.5849 ≤ L) (hu : L ≤ 1.585) (hm : 0 ≤ m)
    (hp : 1.115 * m ≤ p) (hw : w ≤ 26 * m / 50000) :
    L*w + 0.01*m + (L-1)*(P-p) ≤ (L-1)*P - 0.641*m := by
  have a := mul_le_mul_of_nonneg_left hp (show 0 ≤ L-1 by linarith)
  have b := mul_le_mul_of_nonneg_left hw (show 0 ≤ L by linarith)
  linarith only [a,b,mul_le_mul_of_nonneg_right hu hm,
    mul_le_mul_of_nonneg_right hl hm,hm]

end
end MargenDeRachas

#print axioms MargenDeRachas.cuenta
#print axioms MargenDeRachas.veces
#print axioms MargenDeRachas.margen
