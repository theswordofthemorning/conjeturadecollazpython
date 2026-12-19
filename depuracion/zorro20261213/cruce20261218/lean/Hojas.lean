import Level.Count.Main.FinishGain
import Level.Count.Tree.TreeNewGrowth
import Level.Count.Tree.Range
import Level.Count.Forecast.BudgetCompare
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
  Ratón y Leonas. El árbol se corta con 10 834 dígitos ternarios.
  Adaptado de Rahil Banthia, Level/Count/Main/FinishGain.lean, Apache-2.0.
  Se conservan crossing, capacity y la prueba de corte por momentos.
  Cambian el precio logarítmico, la comparación de cardinales y el corte.
-/
namespace Ratón.Flexible
open CollatzLocal CollatzLocal.Narrow Finset Real CollatzPosDens.Level.FixedTime
open FourRoute
open scoped Classical

set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

variable {X : ℕ}

private theorem crossing {x : ℕ} (hx : 0 < x) (hX : 0 < X) (h : X ≤ 4 * x) :
    NewTree.scaleAt x ≤ 15 / exp (0.9016 * log X) := by
  have hh : (X : ℝ) ≤ 4 * x := by exact_mod_cast h
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at ht
  have hc : (20 : ℝ) ^ 1127 ≤ 15 ^ 1250 := by
    exact_mod_cast (show (20 : ℕ) ^ 1127 ≤ 15 ^ 1250 by decide +kernel)
  have hl := log_le_log (by positivity) hc
  rw [log_pow, log_pow, show (20 : ℝ) = 4 * 5 by norm_num,
    log_mul (by positivity) (by positivity)] at hl
  push_cast at hl
  rw [NewTree.scaleAt, le_div_iff₀ (exp_pos _), ← exp_add]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  linarith only [ht, hl]

private theorem capacity {v : ℕ → ℕ} (c : NewTree.RowTable v) (hX : 0 < X) :
    Capacity X (NewTree.densityWeight v) (915 / exp (0.9016 * log X)) := by
  have h := c.cap hX
  refine ⟨h.root, ?_, h.step⟩
  intro x hd hx
  have hh : (NewTree.raw v x : ℝ) ≤ 61 * NewTree.raw v 5 := by exact_mod_cast c.bound x
  have hs := crossing (show 0 < x by omega) hX hx
  have hv : 0 < (NewTree.raw v 5 : ℝ) := Nat.cast_pos.mpr c.tip
  rw [NewTree.densityWeight, div_le_iff₀ hv]
  have he : 0 < NewTree.scaleAt x := exp_pos _
  refine (mul_le_mul hh hs he.le (by positivity)).trans_eq ?_
  ring

theorem volumen (hx : X = 3 ^ 10834) :
    7 / 4 * (2 : ℝ) ^ 15481 ≤ exp (0.9016 * log X) := by
  have h := log_le_log (by positivity : (0 : ℝ) < (7 / 4) ^ 125)
    (by norm_num : (7 / 4 : ℝ) ^ 125 ≤ 2 ^ 101)
  rw [log_pow, log_pow] at h
  push_cast at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp, hx, Nat.cast_pow,
    Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [h, log_two_lt_d9, log_three_gt_d9]

private theorem gasto (hx : X = 3 ^ 10834) : log X ≤ 12432 := by
  rw [hx, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [log_three_lt_d9]

private theorem razon {a b c : ℝ} (ha : 0 < a)
    (ht : 7 / 4 * (a * 2 ^ 14) ≤ b) (hr : 254 / 256 * b ≤ 915 * c) :
    31 * a ≤ c := by
  linarith only [ha, ht, hr]

private theorem total {c : ℕ} (hx : X = 3 ^ 10834)
    (h : 254 / 256 ≤ 915 / exp (0.9016 * log X) * (c : ℝ)) :
    31 * 2 ^ 15467 ≤ c := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at h
  have ht := volumen hx
  rw [show 15481 = 15467 + 14 by decide, pow_add] at ht
  have he := razon (pow_pos (by norm_num : (0 : ℝ) < 2) 15467) ht h
  exact_mod_cast he

def Hoja (x : ℕ) :=
  x < 3 ^ 10834 ∧ 3 ^ 10834 ≤ 4 * x ∧ x % 3 = 2 ∧
    ∃ j ≤ 627690, ∃ E, Trace 5 x j E

theorem hojas (h : NewTree.PrincipalTable) :
    ∃ A : Finset ℕ, 31 * 2 ^ 15467 ≤ A.card ∧ (∀ x ∈ A, Hoja x) ∧ Separated A := by
  obtain ⟨v, hv⟩ := h
  have hx : 5 < 3 ^ 10834 := by decide +kernel
  obtain ⟨A, ha, hb, hc⟩ :=
    FinishGain.cut (capacity hv (Nat.zero_lt_of_lt hx)) hx (gasto rfl)
  exact ⟨A, total (c := A.card) rfl hc, ha, hb⟩

theorem precio {k : ℕ} (hk : 0 < k)
    (hc : (111279984 : ℝ) ≤ scaledLoss 10834 k) : k ≤ 30 * 2 ^ 15467 := by
  have hl : (0:ℝ) < log 2 := log_pos (by norm_num)
  rw [scaledLoss, le_div_iff₀ hl, log_pow, show 10834 - 1 = 10833 by decide] at hc
  push_cast at hc
  have h := log_le_log (by positivity : (0:ℝ) < 2 ^ 5024)
    (by exact_mod_cast (show (2:ℕ) ^ 5024 ≤ 30 ^ 1024 by decide +kernel) :
      (2:ℝ) ^ 5024 ≤ 30 ^ 1024)
  rw [log_pow,log_pow] at h
  push_cast at h
  have hb : (k:ℝ) ≤ 30 * 2 ^ 15467 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow]
    push_cast
    linarith only [hc,h,log_three_lt_d9,log_two_gt_d9]
  exact_mod_cast hb

variable {F A : Finset ℕ} {C : ℕ}

private theorem perdida {q R d : ℕ} (h : Deficit F q R C d) (hk : 0 < bad F q R C 2) :
    (d:ℝ) ≤ scaledLoss (q+R) (bad F q R C 2) :=
  (scaledLoss_iff hk).mpr (h 2 (.inr rfl))

theorem recargo (h : Deficit F 2400 8434 C 111279984) :
    bad F 2400 8434 C 2 ≤ 30 * 2 ^ 15467 := by
  rcases Nat.eq_zero_or_pos (bad F 2400 8434 C 2) with q|q
  · exact q.le.trans (Nat.zero_le _)
  apply precio q
  have hr := perdida h q
  rw [Nat.cast_ofNat, show 2400 + 8434 = 10834 by decide] at hr
  exact hr

private theorem resta {a b u p : ℕ} (ha : 31*p ≤ a) (hu : u ≤ 30*p)
    (hb : a ≤ b + u) : p ≤ b := by omega

theorem elegidas (h : Deficit F 2400 8434 C 111279984)
    (ha : 31 * 2 ^ 15467 ≤ A.card) (hm : ∀ x ∈ A, Hoja x) :
    2 ^ 15467 ≤ #{x ∈ A | Routed F 2400 8434 C x} :=
  resta ha (recargo h) (FinishGain.discard (F := F) (R := 8434) (C := C)
    (by decide : 0 < 2400) fun x hx => ⟨(hm x hx).1, (hm x hx).2.2.1⟩)

#print axioms volumen
#print axioms hojas
#print axioms precio
#print axioms recargo
#print axioms elegidas
end Ratón.Flexible
