import VicunasMenores

namespace VicunasMenores.Escalon

theorem componer (i j n : ℕ) : I (i+j) n = I j (I i n) := by
  induction i generalizing n with
  | zero => simp [I]
  | succ i ih => simpa only [Nat.succ_add, I] using ih (T n)

theorem prefijo (k : ℕ) :
    I 8 (768*k+483) = I 2 (12*k+7) ∧
    ∀ j ≤ 8, 12*k+7 < I j (768*k+483) := by
  have a : T (768*k+483) = 1152*k+725 := by unfold T; split <;> omega
  have b : T (1152*k+725) = 1728*k+1088 := by unfold T; split <;> omega
  have c : T (1728*k+1088) = 864*k+544 := by unfold T; split <;> omega
  have d : T (864*k+544) = 432*k+272 := by unfold T; split <;> omega
  have e : T (432*k+272) = 216*k+136 := by unfold T; split <;> omega
  have f : T (216*k+136) = 108*k+68 := by unfold T; split <;> omega
  have g : T (108*k+68) = 54*k+34 := by unfold T; split <;> omega
  have h : T (54*k+34) = 27*k+17 := by unfold T; split <;> omega
  have u : T (12*k+7) = 18*k+11 := by unfold T; split <;> omega
  have v : T (18*k+11) = 27*k+17 := by unfold T; split <;> omega
  constructor
  · simp only [I, a, b, c, d, e, f, g, h, u, v]
  · intro j hj
    have casos : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
    rcases casos with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [I, a, b, c, d, e, f, g, h] <;> omega

theorem retorno_del_minimo (k : ℕ)
    (suelo : ∀ r, 12*k+7 ≤ I r (768*k+483))
    (caida : ∃ r, 64 * I r (768*k+483) ≤ 768*k+483) :
    ∃ p > 0, I p (12*k+7) = 12*k+7 := by
  obtain ⟨r, hr⟩ := caida
  have inf := suelo r
  have igual : I r (768*k+483) = 12*k+7 := by omega
  obtain ⟨cita, previo⟩ := prefijo k
  have hr8 : 8 < r := by
    by_contra! hr8
    exact (Nat.ne_of_lt (previo r hr8)) igual.symm
  refine ⟨2+(r-8), by omega, ?_⟩
  calc I (2+(r-8)) (12*k+7) = I (r-8) (I 2 (12*k+7)) := componer ..
       _ = I (8+(r-8)) (768*k+483) := by rw [← cita, ← componer]
       _ = 12*k+7 := by rwa [show 8+(r-8)=r by omega]

end VicunasMenores.Escalon

#print axioms VicunasMenores.Escalon.prefijo
#print axioms VicunasMenores.Escalon.retorno_del_minimo
