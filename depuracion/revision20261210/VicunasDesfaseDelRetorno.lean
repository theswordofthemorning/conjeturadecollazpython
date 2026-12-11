import VicunasMenores

namespace VicunasMenores

/-- Una pareja del retorno no puede estar en el mismo camino a desfase fijo
cuando su menor sitio supera la cota del desfase. -/
theorem cota_desfase_retorno (d p : ℕ)
    (h : I d p = 9*p+2 ∨ I d (9*p+2) = p) : p < 3^(d+1) := by
  rcases d with _ | d
  · simp only [I] at *
    omega
  let B : ℕ := 2^(d+1)
  let C : ℕ := 3^(d+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := Nat.pow_le_pow_left (by decide) _
  change p < 3^(d+1)*3
  rcases h with h | h
  · let a : ℕ := 3^(S (d+1) p)
    obtain ⟨lo,hi⟩ := aditivo (d+1) p
    rw [h] at lo hi
    change a*p ≤ B*(9*p+2) at lo
    change B*(9*p+2+1) ≤ a*p+C at hi
    have impar : Odd (3^(S (d+1) p) : ℕ) := (show Odd (3 : ℕ) by decide).pow
    obtain ⟨v,hv⟩ := impar
    have ne : a ≠ 9*B := by
      dsimp [a,B]
      rw [pow_succ (2 : ℕ)]
      omega
    rcases lt_or_gt_of_ne ne with lt | gt
    · have aux := Nat.mul_le_mul_right p (show a+1 ≤ 9*B by omega)
      change p < C*3
      nlinarith only [hi,aux,hB,hC]
    · have aux := Nat.mul_le_mul_right p (show 9*B+1 ≤ a by omega)
      change p < C*3
      nlinarith only [lo,aux,hBC,hC]
  · let a : ℕ := 3^(S (d+1) (9*p+2))
    have ha : 0 < a := by dsimp [a]; positivity
    have hac : a ≤ C := Nat.pow_le_pow_right (by decide) (impares_le _ _)
    obtain ⟨lo,hi⟩ := aditivo (d+1) (9*p+2)
    rw [h] at lo hi
    change a*(9*p+2) ≤ B*p at lo
    change B*(p+1) ≤ a*(9*p+2)+C at hi
    have lt : 9*a < B := by
      by_contra! hn
      have aux := Nat.mul_le_mul_right p hn
      nlinarith only [aux,lo,ha]
    have aux := Nat.mul_le_mul_right p (show 9*a+1 ≤ B by omega)
    change p < C*3
    nlinarith only [aux,hi,hB,hac]

end VicunasMenores

#print axioms VicunasMenores.cota_desfase_retorno
