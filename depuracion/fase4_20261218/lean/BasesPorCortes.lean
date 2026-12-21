import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Selección simultánea de una base en cada tramo de una tabla finita.
Se trabaja sobre ℚ. El espacio puede ser el dual de un subespacio fijo. -/
namespace CortesLineales
open Finset Module Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def generado (v : ℕ → V) (R : Finset ℕ) : Submodule ℚ V :=
  span ℚ (v '' (R : Set ℕ))

theorem cuenta {v : ℕ → V} {I : Finset ℕ} (hi : LinearIndepOn ℚ v I) :
    finrank ℚ (generado v I) = I.card := by
  unfold generado
  rw [Set.image_eq_range, finrank_span_eq_card hi.linearIndependent]
  simp

theorem base (v : ℕ → V) (p : ℕ → ℕ) (R : Finset ℕ) :
    ∃ I ⊆ R, LinearIndepOn ℚ v I ∧ generado v I = generado v R ∧
      ∀ m, generado v (I.filter fun i => p i ≤ m) =
        generado v (R.filter fun i => p i ≤ m) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with h|h
    · subst R
      exact ⟨∅, Subset.rfl, by simp, rfl, fun _ => rfl⟩
    obtain ⟨a,ha,mayor⟩ := R.exists_max_image p h
    obtain ⟨I,hi,libre,igual,tramo⟩ := ih (R.erase a) (erase_ssubset ha)
    have menor : I ⊆ R := hi.trans (erase_subset ..)
    have quita (m : ℕ) (hm : ¬p a ≤ m) :
        ((R.erase a).filter fun i => p i ≤ m) = R.filter fun i => p i ≤ m := by
      ext i
      simp only [mem_filter, mem_erase]
      grind
    by_cases hmem : v a ∈ generado v I
    · have completo : generado v I = generado v R := by
        conv_rhs => rw [← insert_erase ha]
        unfold generado at *
        rw [igual] at hmem ⊢
        rw [coe_insert, Set.image_insert_eq, span_insert_eq_span hmem]
      refine ⟨I, menor, libre, completo, fun m => ?_⟩
      by_cases hm : p a ≤ m
      · rw [filter_eq_self.mpr (fun i h => (mayor i (menor h)).trans hm),
            filter_eq_self.mpr (fun i h => (mayor i h).trans hm)]
        exact completo
      · rw [tramo, quita m hm]
    · have libre' : LinearIndepOn ℚ v (insert a I : Finset ℕ) := by
        rw [coe_insert]
        exact libre.insert hmem
      have completo : generado v (insert a I) = generado v R := by
        conv_rhs => rw [← insert_erase ha]
        unfold generado at *
        simp only [coe_insert, Set.image_insert_eq, span_insert, igual]
      refine ⟨insert a I, insert_subset ha menor, libre', completo, fun m => ?_⟩
      by_cases hm : p a ≤ m
      · have sub : insert a I ⊆ R := insert_subset ha menor
        rw [filter_eq_self.mpr (fun i h => (mayor i (sub h)).trans hm),
            filter_eq_self.mpr (fun i h => (mayor i h).trans hm)]
        exact completo
      · rw [filter_insert, ite_eq_right hm, tramo, quita m hm]

end CortesLineales

#print axioms CortesLineales.cuenta
#print axioms CortesLineales.base
