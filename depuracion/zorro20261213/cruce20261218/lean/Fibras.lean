import Cola

/-!
  Precio armónico con fecha y peso dados. Partimos de la descomposición de
  R. Banthia en Level/Descent/Paths/Pin.lean (Apache 2.0). Aquí se trabaja
  con una ganancia común y el intervalo de todos los enteros posibles.
-/
namespace Fibras
open Finset CollatzLocal.Power CollatzLocal.Descent CollatzLocal.Slide
open CollatzLocal.Rival
variable {H z t k : ℕ} {S : Finset ℕ}

theorem tramo {g : ℝ} (hg : 0 < g) (hu : g ≤ 1) (hz : 2350 ≤ z)
    (h : ∀ x ∈ S, g * x ≤ z ∧ (z : ℝ) ≤ g * x + 47) :
    harm S ≤ 49 / z := by
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,harm,sum_empty]
    positivity
  let a := S.min' ne
  let b := S.max' ne
  have hb : b ∈ S := max'_mem _ _
  have ha : a ∈ S := min'_mem _ _
  have c : (S.card:ℝ) + a ≤ b + 1 := by
    have h1 : S ⊆ Icc a b := fun _ hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have h2 := card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : a ≤ b := min'_le _ _ hb
    exact_mod_cast (show S.card + a ≤ b + 1 by omega)
  have ancho : (S.card:ℝ)*g ≤ 48 := by
    linarith only [mul_le_mul_of_nonneg_right c hg.le,(h a ha).2,(h b hb).1,hu]
  have grande : (2350:ℝ) ≤ z := by exact_mod_cast hz
  have margen : 0 < (z:ℝ) - 47 := by linarith
  calc
    _ ≤ ∑ _ ∈ S, g / (z-47:ℝ) := by
      refine sum_le_sum fun x hx => ?_
      have hxg : (z:ℝ)-47 ≤ g*x := by linarith only [(h x hx).2]
      have hp : 0 < (x:ℝ) := pos_of_mul_pos_right (margen.trans_le hxg) hg.le
      rwa [div_le_div_iff₀ hp margen,one_mul]
    _ = (S.card:ℝ)*g / (z-47:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_div_assoc]
    _ ≤ 48 / (z-47:ℝ) := div_le_div_of_nonneg_right ancho margen.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ margen (by linarith)]
      linarith

theorem receptor (hz : 2350 ≤ z) (h : ∀ x ∈ S, Tracks H x z) :
    harm S ≤ (256 * (H:ℝ))^2 * (49 / z) := by
  classical
  unfold Tracks at h
  choose! hora ht hc hg hl hu using h
  let U := range (256*H)
  rw [sq,mul_assoc,show (256:ℝ)*H = (U.card:ℝ) by simp [U]]
  refine harm_total hora (fun x hx => mem_range.mpr (ht x hx)) ?_
  intro i _
  refine harm_total (fun x => oddCount x i) ?_ ?_
  · intro x hx
    obtain ⟨a,e⟩ := mem_filter.mp hx
    exact mem_range.mpr (e ▸ hc x a)
  intro w _
  let A := (S.filter fun x => hora x = i).filter fun x => oddCount x i = w
  by_cases ne : A.Nonempty
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨am,hw⟩ := mem_filter.mp ha
    obtain ⟨as,he⟩ := mem_filter.mp am
    refine tramo (gain_pos a i) (by rw [← he]; exact hg a as) hz ?_
    intro x hx
    obtain ⟨xm,xw⟩ := mem_filter.mp hx
    obtain ⟨xs,xe⟩ := mem_filter.mp xm
    have e : gain a i = gain x i := by rw [gain,gain,hw,xw]
    rw [e,←xe]
    exact ⟨hl x xs,hu x xs⟩
  · change harm A ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne,harm,sum_empty]
    positivity

#print axioms tramo
#print axioms receptor
end Fibras
