import Level.Count.Shift.SweepReady

/-!
  Ratón y Leonas. Se reutilizan las leyes locales de entropía de Banthia
  en Sweep. Se eligen por separado el corte de la rama corta y el de
  la larga, permitiendo precios y precisiones anteriores distintos.
-/
namespace Ratón.Flexible
open CollatzLocal.Narrow CollatzLocal.Narrow.Sweep

variable {F : Finset ℕ} {R S C E D m s t x z y : ℕ}

/-- Basta un límite para toda ley soportada en las clases que fallan. -/
theorem uniforme (h : ∀ p, State F (2400+R) E p → (y:ℝ) ≤ loss p) :
    Deficit F 2400 R E y := by
  intro i hi
  rcases Nat.eq_zero_or_pos (bad F 2400 R E i) with he|he
  · rw [he,zero_pow (by decide : (65536:ℕ) ≠ 0),zero_mul]
    exact Nat.zero_le _
  obtain ⟨p,hp,hv⟩ := initial hi he
  exact (scaledLoss_iff he).mp (hv ▸ h p hp)

/-- Coste común del tramo de m bloques completos y dos tramos de borde. -/
def Cabe (R C E D m s : ℕ) :=
  2400 + R + 13 * (m+1) ≤ 12000 ∧ 183 ≤ D ∧ 0 < s ∧ m < 100 ∧
    317 * (2400 + R + 13 * (m+1) - 1) ≤ 200 * (m*D + 238) ∧
    C + 63 + D * (m+1) ≤ E

instance (R C E D m s : ℕ) : Decidable (Cabe R C E D m s) := by
  unfold Cabe
  infer_instance

theorem cobrar {p : Block.Coord (2400+(R+13*(m+1))) → ℝ}
    (a : Deficit F 2400 R C x) (hg : CubeGain (D-91) 8 s t)
    (hc : Cabe R C E D m s) (h : State F (2400+(R+13*(m+1))) E p) :
    50*(phaseNum D t:ℝ)*(loss p - noise p 155) ≤
      (phaseDen D s t:ℝ) * (50*(loss p - x) + 65536) := by
  obtain ⟨hN,hD,hs,hm,hu,he⟩ := hc
  have hA : admissible F (2400+R+13*(m+1)) E (loss p) (noise p 155) := by
    rw [Nat.add_assoc]
    exact ⟨p,h,rfl,rfl⟩
  have hb : LocalBlocks F := active_blocks Compact.full91 Compact.full60 F
  exact (finish_steps hb a hN hD hs hm hu he hg hA).total hD hs

def Ultima (D s t x y : ℕ) :=
  50*phaseDen D s t*y + 50*phaseNum D t*(155*65536) + phaseDen D s t*65536 ≤
    50*phaseDen D s t*x + 50*phaseNum D t*y

instance (D s t x y : ℕ) : Decidable (Ultima D s t x y) := by
  unfold Ultima
  infer_instance

theorem cerrar (a : Deficit F 2400 R C x) (hg : CubeGain (D-91) 8 s t)
    (hc : Cabe R C E D m s) (hu : Ultima D s t x y) :
    Deficit F 2400 (R+13*(m+1)) E y := by
  apply uniforme
  intro p hp
  have hb := cobrar a hg hc hp
  have h := mul_le_mul_of_nonneg_left (first_bill hp.nn hp.sum)
    (Nat.cast_nonneg (α:=ℝ) (phaseNum D t))
  have he : (phaseNum D t:ℝ) < phaseDen D s t := by
    exact_mod_cast phaseNum_lt hc.2.1 hc.2.2.1 t
  unfold Ultima at hu
  have q := (Nat.cast_le (α:=ℝ)).mpr hu
  push_cast at q
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [hb,h,q]

def Bifurca (D s t x z y : ℕ) :=
  50*(143*phaseDen D s t + 1647*phaseNum D t)*y + 143*phaseDen D s t*65536 ≤
    143*50*phaseDen D s t*x + 50*1790*phaseNum D t*z

instance (D s t x z y : ℕ) : Decidable (Bifurca D s t x z y) := by
  unfold Bifurca
  infer_instance

set_option maxHeartbeats 1400000 in
theorem unir (a : Deficit F 2400 R C x)
    (b : Deficit F 2400 (R+13*(m+1)) S z) (hg : CubeGain (D-91) 8 s t)
    (hc : Cabe R C (E-123) D m s) (hl : S+278 ≤ E) (hu : Bifurca D s t x z y) :
    Deficit F 2400 (R+13*(m+1)+13) E y := by
  apply uniforme
  intro p hp
  have paso : admissible F (2400+(R+13*(m+1))+13) E (loss p) (noise p 155) := by
    rw [Nat.add_assoc 2400]
    exact ⟨p,hp,rfl,rfl⟩
  obtain ⟨w,hw,he,_⟩ := paso
  obtain ⟨u,v,h₁,h₂,hq,hg₁⟩ :=
    preliminary (n := 2400+(R+13*(m+1))) (e := E) Compact.full91 Compact.full60 longLayout
      (by omega) (by omega) hw
  have hb := cobrar a hg hc h₂
  have hz := terminal h₁ (by omega) b
  have he' : (phaseNum D t:ℝ) < phaseDen D s t := by
    exact_mod_cast phaseNum_lt hc.2.1 hc.2.2.1 t
  have h₃ := mul_le_mul_of_nonneg_left hg₁ (Nat.cast_nonneg (α:=ℝ) (phaseNum D t))
  have h₄ := mul_le_mul_of_nonneg_left hq (sub_pos.mpr he').le
  have h₅ := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (phaseNum D t))
  have ht : 0 < 143*(phaseDen D s t:ℝ) + 1647*phaseNum D t := by
    have hx := lt_of_le_of_lt (Nat.cast_nonneg _) he'
    positivity
  unfold Bifurca at hu
  have q := (Nat.cast_le (α:=ℝ)).mpr hu
  push_cast at q
  rw [← he]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hb,h₃,h₄,h₅,q]

#print axioms uniforme
#print axioms cobrar
#print axioms cerrar
#print axioms unir
end Ratón.Flexible
