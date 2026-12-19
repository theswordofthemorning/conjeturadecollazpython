import UnSoloCruce
import SaldoFino

/-!
  Adaptación de Budget, Remainder, Paths y Net, Copyright 2026
  Rahil Banthia, Apache 2.0. Un límite conjunto de las fechas de la
  derecha y sesenta factores de 1/2 en la cota del residuo.
-/
namespace Capas.Energia
open Finset Filter Topology CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open scoped Classical
variable {F : ℕ → Prop} {A p : ℝ} {S : Finset ℕ}

theorem fuente (budget : BandCost F A)
    (h : ∀ x ∈ S, x < 2 ^ 2600000 ∧ Source F x) :
    harm S ≤ A + 0.000002 := by
  classical
  let L := fun x : ℕ => x < 2 ^ 218000
  let U := fun x : ℕ => x < 2 ^ 238000
  let V := S.filter fun x => ¬L x
  have hs : harm S = harm (S.filter L) + harm V := harm_parts S L
  have h1 : harm (S.filter L) ≤ 0.000001 := by
    apply before
    intro x hx
    obtain ⟨hx',hl⟩ := mem_filter.mp hx
    exact ⟨(h x hx').2.1,hl,(h x hx').2.2.2.1⟩
  have h2 : harm (V.filter U) ≤ A := by
    apply budget
    intro x hx
    obtain ⟨hv,hu⟩ := mem_filter.mp hx
    obtain ⟨hx',hl⟩ := mem_filter.mp hv
    exact ⟨(h x hx').2.1,le_of_not_gt hl,hu,(h x hx').2.2.1⟩
  have h3 : harm (V.filter fun x => ¬U x) ≤ 0.000001 := by
    apply despues
    intro x hx
    obtain ⟨hv,hu⟩ := mem_filter.mp hx
    have hh := h x (mem_filter.mp hv).1
    exact ⟨le_of_not_gt hu,hh.1,hh.2.2.2.2⟩
  rw [hs, harm_parts V U]
  linarith

theorem residuo (F : ℕ → Prop) : remaining F 2340000 ≤ 0.000001 := by
  unfold remaining
  refine (sum_le_sum fun k _ => cell_sum F (k + 1) 2340000).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range, show (2340000 : ℕ) = 20 * 117000 by decide,
    pow_mul (3 / 4 : ℝ), mul_assoc (4 : ℝ), ← mul_pow]
  have h1 : (6 * ((3 / 4 : ℝ) ^ 20)) ^ 117000 ≤ (1 / 2 : ℝ) ^ 60 :=
    (pow_le_pow_left₀ (by positivity) (by norm_num : 6 * ((3 / 4 : ℝ) ^ 20) ≤ 1 / 2)
       117000).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg _)).trans
  norm_num

theorem cuenta (hf : Stable F) (budget : BandCost F A) (S : Finset ℕ)
    (hS : ∀ x ∈ S, Odd x ∧ x < 2 ^ 2600000) :
    ∑ t ∈ range 2340000, ∑ x ∈ S, flow F (t + 1) 0 x ≤ A + 0.000002 := by
  rw [sum_comm]
  apply le_trans (sum_le_sum fun x hx => one_path hf (hS x hx).1)
  rw [← sum_filter]
  apply fuente budget
  intro x hx
  exact ⟨(hS x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩

theorem inicial {F : ℕ → Prop} {A : ℝ} (hf : Stable F) (budget : BandCost F A) :
    ∑ k ∈ Ico 87000 117000, net F firstScale k ≤ A + 0.000003 := by
  have hs := cuenta hf budget ((range (span 2340000)).filter Odd) (by
    intro x hx
    exact ⟨(mem_filter.mp hx).2, (mem_range.mp (mem_filter.mp hx).1).trans_le span_max⟩)
  rw [← received, initial] at hs
  linarith only [hs, residuo F]

theorem libros (hf : Stable F) (ht : Tendsto (average F) atTop (𝓝 p))
    (hb : BandCost F A) : 30000 * kappa * p ≤ A + 0.535003 := by
  have h := saldo hf ht (inicial hf hb)
  linarith only [h]

#print axioms fuente
#print axioms residuo
#print axioms cuenta
#print axioms inicial
#print axioms libros
end Capas.Energia
