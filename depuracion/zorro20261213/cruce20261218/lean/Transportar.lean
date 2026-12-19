import PorDebajo

/-!
  Un solo conjunto de errores para todas las decisiones sobre el mínimo.
  La transferencia admite cualquier traslación fija de la progresión.
-/
namespace Lector
open Finset Filter Topology CollatzLocal CollatzLocal.Power
open scoped Classical
variable {P Q R : ℕ → Prop} {u r : ℕ} {p : ℝ}

theorem lleno (h : Tendsto (proportion R) atTop (𝓝 1)) :
    Ceiling.CommonDensity R 1 := by
  intro u r hu
  let v := u+r
  have hv : 0 < v := by dsimp [v]; omega
  have hm : Tendsto (fun n => v*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hv) tendsto_id
  have hl : Tendsto (fun n => 1 - (v:ℝ)*(1-proportion R (v*n))) atTop (𝓝 1) := by
    simpa using (((h.comp hm).const_sub 1).const_mul (v:ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    let A := (range n).filter fun i => R (u*i+r)
    let B := (range (v*n)).filter R
    have e : #{i ∈ range n | ¬ R (u*i+r)} ≤ #{i ∈ range (v*n) | ¬ R i} := by
      refine card_le_card_of_injOn (fun i => u*i+r) ?_ ?_
      · intro i hi
        obtain ⟨hi,hs⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨mem_range.mpr ?_,hs⟩
        have hi' := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hu
        have h' := Nat.le_mul_of_pos_right r hn
        dsimp only [v]
        rw [Nat.add_mul]
        omega
      · intro i _ j _ h
        exact Nat.mul_left_cancel hu (Nat.add_right_cancel h)
    have a : #A + #{i ∈ range n | ¬ R (u*i+r)} = n := (card_filter_add_card_filter_not (fun i => R (u*i+r))).trans (card_range _)
    have b : #B + #{i ∈ range (v*n) | ¬ R i} = v*n :=
      (card_filter_add_card_filter_not R).trans (card_range _)
    have c : (n:ℝ) + #B ≤ #A + (v:ℝ)*n := by
      exact_mod_cast (show n + #B ≤ #A + v*n by omega)
    change 1 - (v:ℝ)*(1-(#B:ℝ)/((v*n:ℕ):ℝ)) ≤ (#A:ℝ)/n
    rw [Nat.cast_mul]
    field_simp
    linarith only [c]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range n)

theorem cerca (h : ∀ x, R x → (P x ↔ Q x)) (u r n : ℕ) :
    |proportion (fun i => P (u*i+r)) n - proportion (fun i => Q (u*i+r)) n| ≤
      proportion (fun i => ¬R (u*i+r)) n := by
  let A (F : ℕ → Prop) := (range n).filter fun i => F (u*i+r)
  have lado (F G E : ℕ → Prop) (heq : ∀ i, ¬R i → E i) (hg : ∀ x, R x → F x → G x) :
      (#(A F):ℝ)/n - (#(A G):ℝ)/n ≤ (#(A E):ℝ)/n := by
    have hs : A F ⊆ A G ∪ A E := by
      intro i hi
      obtain ⟨ha,hf⟩ := mem_filter.mp hi
      by_cases he : R (u*i+r)
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,hg _ he hf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,heq _ he⟩)
    rw [sub_le_iff_le_add',←add_div]
    have c : #(A F) ≤ #(A G) + #(A E) := (card_le_card hs).trans (card_union_le _ _)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr c |>.trans_eq (Nat.cast_add ..)) (by positivity)
  exact abs_sub_le_iff.mpr ⟨lado P Q (fun i => ¬R i) (fun _ v => v) (fun x hx => (h x hx).mp),
    lado Q P (fun i => ¬R i) (fun _ v => v) (fun x hx => (h x hx).mpr)⟩

theorem traslada (hr : Ceiling.CommonDensity R 1) (hp : Ceiling.CommonDensity P p)
    (h : ∀ x, R x → (P x ↔ Q x)) : Ceiling.CommonDensity Q p := by
  intro u r hu
  have t := Auditoria.negativa hr u r hu
  rw [sub_self] at t
  have a := (hp u r hu).sub t
  have b := (hp u r hu).add t
  rw [sub_zero] at a
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
  · exact Eventually.of_forall fun n => sub_le_comm.mp (abs_sub_le_iff.mp (cerca h u r n)).1
  · exact Eventually.of_forall fun n => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (cerca h u r n)).2

#print axioms lleno
#print axioms cerca
#print axioms traslada
end Lector
