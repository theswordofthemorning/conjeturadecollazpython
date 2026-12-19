import Level.Descent.Base.CurveMax
import Level.Descent.Density.Net

/-!
  En el extremo derecho de la fuente se usa un único cruce de la barrera.
  La fecha puede depender del origen. Adaptación de Calm.rank_calm,
  Budget y Remainder, Copyright 2026 Rahil Banthia, Apache 2.0.
-/
namespace Capas.Energia
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Curve
open scoped Classical

variable {S : Finset ℕ} {n : ℕ}

theorem exp33 : (2:ℝ)*10^14 ≤ Real.exp 33 := by
  have he : (2.718:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := pow_le_pow_left₀ (by norm_num) he 33
  rw [← Real.exp_nat_mul,mul_one] at h
  norm_num at h
  exact le_trans (by norm_num) h

theorem alta {x : ℕ} (hn : 238000 ≤ n) (hx : 2^n ≤ x) (he : RightEvent x) :
    Stops (2*10^14) (1/60) n (x-2^n) := by
  obtain ⟨i,_,ho,hu⟩ := he
  let d := min i n
  have hd : d ≤ n := min_le_right _ _
  have ht : n+2*oddCount x d ≤ d+234012 := high_test hx ho hu
  have h := count_period (x-2^n) n d hd
  rw [Nat.sub_add_cancel hx] at h
  refine ⟨d,hd,exp33.trans (large_pair (by norm_num) ?_)⟩
  rw [offset,←h]
  have v : (n:ℝ)+2*oddCount x d ≤ d+234012 := by exact_mod_cast ht
  have w : (238000:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [v,w,(Nat.cast_le.mpr hd : (d:ℝ) ≤ n),
    neg_le_abs (2*(oddCount x d:ℝ)-d)]

theorem octava_alta (hn : 238000 ≤ n) (sub : S ⊆ octave n)
    (h : ∀ x ∈ S, RightEvent x) : harm S ≤ 1/10^14 := by
  let U := S.image fun x => x-2^n
  have hu : U ⊆ range (2^n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have he := (mem_Ico.mp (sub hx)).2
    rw [pow_succ] at he
    exact mem_range.mpr (by omega)
  have he : U.card = S.card := by
    refine card_image_iff.mpr ?_
    intro x hx y hy e
    have := (mem_Ico.mp (sub hx)).1
    have := (mem_Ico.mp (sub hy)).1
    dsimp at e
    omega
  have hv : (U.card:ℝ)*(2*10^14) ≤ 2*(2:ℝ)^n := by
    apply stopped_count (by norm_num) (1/60) _ _ hu
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact alta hn (mem_Ico.mp (sub hx)).1 (h x hx)
  rw [he] at hv
  calc
    harm S ≤ ∑ _x ∈ S, 1/(2:ℝ)^n := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (mem_Ico.mp (sub hx)).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hv]

set_option exponentiation.threshold 2600000 in
theorem despues (h : ∀ x ∈ S, 2^238000 ≤ x ∧ x < 2^2600000 ∧ RightEvent x) :
    harm S ≤ 0.000001 := by
  have h1 (x : ℕ) (hx : x ∈ S) : Nat.log 2 x ∈ Ico 238000 2600000 := by
    have hp : x≠0 := (lt_of_lt_of_le (by positivity) (h x hx).1).ne'
    refine mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) ?_,Nat.log_lt_of_lt_pow hp ?_⟩
    · exact (h x hx).1
    · exact (h x hx).2.1
  have h2 (m : ℕ) (hm : m ∈ Ico 238000 2600000) :
      harm (S.filter fun x => Nat.log 2 x = m) ≤ 1/10^14 := by
    refine octava_alta (mem_Ico.mp hm).1 ?_ fun x hx => (h x (mem_filter.mp hx).1).2.2
    intro x hx
    obtain ⟨hg,he⟩ := mem_filter.mp hx
    exact mem_Ico.mpr (rank_bounds (lt_of_lt_of_le (by positivity) (h x hg).1) he)
  exact (harm_total _ h1 h2).trans (by rw [Nat.card_Ico]; norm_num)

#print axioms alta
#print axioms octava_alta
#print axioms despues
end Capas.Energia
