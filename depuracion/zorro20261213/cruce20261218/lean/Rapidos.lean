import CorteMovil
import Bloques

/-!
  Los plazos están en pasos de T. La suma de recíprocos descarta
  simultáneamente TODOS los orígenes lentos a partir de cualquier corte.
-/
namespace Fibras
open Finset CollatzLocal.Power CollatzLocal.Descent CollatzLocal.Slide
open CollatzLocal.Rival Auditoria
open scoped Classical

def Rapido (x : ℕ) : Prop :=
  ∃ j ≤ 512 * Nat.log 2 x, advance x j < (Nat.log 2 x)^42

def lento (x : ℕ) : Prop := ¬Rapido x

def inicio (n : ℕ) : ℕ := 2^(2^n)

noncomputable def K : ℝ := (512:ℝ)^2*49 / (1-r)

theorem Kpos : 0 < K := div_pos (by norm_num) (sub_pos.mpr razones.2.1)

theorem ascenso (n : ℕ) : inicio n ≤ inicio (n+1) :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem gasto {n : ℕ} (hn : 8 ≤ n) :
    ∑ x ∈ Ico (inicio n) (inicio (n+1)), costeQ lento x ≤ K*factor^n := by
  let S := (Ico (inicio n) (inicio (n+1))).filter lento
  have hs (x : ℕ) (hx : x ∈ S) :
      x < 2^(2^(n+1)) ∧ Stays (2^(42*n)) (256*2^(n+1)) x := by
    obtain ⟨hm,h⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    refine ⟨hu,fun j hj => ?_⟩
    have he : 2^n ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hl
    have ht : j ≤ 512 * Nat.log 2 x := by rw [pow_succ] at hj; omega
    have hb : (Nat.log 2 x)^42 ≤ advance x j :=
      le_of_not_gt fun e => h ⟨j,ht,e⟩
    rw [Nat.mul_comm 42,pow_mul]
    exact (Nat.pow_le_pow_left he 42).trans hb
  rw [show (∑ x ∈ Ico (inicio n) (inicio (n+1)), costeQ lento x) = harm S
        from by simp only [costeQ, ←sum_filter,S,harm]]
  refine (coste (by omega : 312 ≤ 42*n) (by positivity) hs).trans_eq ?_
  rw [K, factor, mul_pow 4, ←pow_mul, pow_mul r 42, Nat.cast_pow, Nat.cast_ofNat,
    pow_succ (2:ℝ),show (4:ℝ) = 2^2 by norm_num, ←pow_mul (2:ℝ),Nat.mul_comm 2 n, pow_mul]
  ring

theorem bloque (n : ℕ) :
    ∑ x ∈ range (inicio (8+n)), costeQ lento x ≤
      (∑ x ∈ range (inicio 8), costeQ lento x) + ∑ i ∈ range n, K*factor^(8+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,←sum_range_add_sum_Ico _ (ascenso _),sum_range_succ,←add_assoc]
    exact add_le_add ih (gasto (by omega))

theorem serie : Summable (costeQ lento) := by
  have hf := razones.2.2.1
  have hk := Kpos
  have hs : Summable (fun i : ℕ => K*factor^(8+i)) := by
    have u := (summable_geometric_of_lt_one hf.le razones.2.2.2).mul_left (K*factor^8)
    simpa only [pow_add,←mul_assoc] using u
  apply summable_of_sum_range_le (c :=
    (∑ x ∈ range (inicio 8), costeQ lento x) + ∑' i : ℕ, K*factor^(8+i))
      (coste_positivo lento)
  intro n
  have hn : n ≤ inicio (8+n) := by
    refine (Nat.le_add_left _ 8).trans ?_
    exact (Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun _ _ _ => coste_positivo _ _)).trans ((bloque n).trans ?_)
  exact add_le_add le_rfl (hs.sum_le_tsum _ (fun i _ => mul_nonneg hk.le (pow_nonneg hf.le (8+i))))

#print axioms gasto
#print axioms bloque
#print axioms serie
end Fibras
