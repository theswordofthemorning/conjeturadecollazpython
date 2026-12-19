import Treinta

/-!
  Conversión a la unidad de tiempo de C. Se generaliza el radio de
  Paths/Finite.lean de R. Banthia (Apache-2.0).
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve
open scoped Classical
open Auditoria
noncomputable section
variable {x i t : ℕ} {R : ℝ}

theorem regular_step (hx : 0 < x) :
    0 < collatz x ∧ |Real.log (collatz x) + speed - Real.log x| ≤ 3 := by
  have h : x ≤ 2 * collatz x ∧ collatz x ≤ 4 * x := by unfold collatz; split <;> omega
  have hp : 0 < collatz x := by omega
  have lo := Real.log_le_log (by positivity : (0 : ℝ) < x)
    (show (x : ℝ) ≤ 2 * collatz x by exact_mod_cast h.1)
  have hi := Real.log_le_log (by positivity : (0 : ℝ) < collatz x)
    (show (collatz x : ℝ) ≤ 4 * x by exact_mod_cast h.2)
  rw [Real.log_mul (by positivity) (by positivity)] at lo hi
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hi
  push_cast at hi
  exact ⟨hp, abs_le.mpr (by constructor <;>
    linarith only [hi, lo, Real.log_two_lt_d9, speed_bounds.1, speed_bounds.2])⟩

theorem follows_time (hx : 0 < x) (hi : i ≤ clock x t)
    (h : ∀ a ≤ t, Accurate x a (R)) :
    0 < collatz^[i] x ∧ |Real.log (collatz^[i] x) + speed * i - Real.log x| ≤
        2 * R + 3 := by
  obtain ⟨s, hs, e⟩ := covers_time hi
  have hc := clock_error (h s hs)
  have hp := positive hx s
  rcases e with rfl|rfl
  · rw [ordinary]
    exact ⟨hp, hc.trans (by linarith)⟩
  · rw [Function.iterate_succ_apply', ordinary, Nat.cast_succ]
    obtain ⟨h1, h2⟩ := regular_step hp
    rw [abs_le] at hc h2
    refine ⟨h1, abs_le.mpr ?_⟩
    constructor <;> linarith only [hc, h2]

def anchoC (x : ℕ) : ℝ := 2*error x+30*Real.log (rango x)+3

theorem altura {y : ℕ} (hy : 0 < y) (hu : y < (rango x)^30) :
    Real.log y ≤ 30*Real.log (rango x) := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<y) (Nat.cast_le.mpr hu.le)
  rw [Nat.cast_pow,Real.log_pow] at h
  simpa only [Nat.cast_ofNat] using h

theorem pasaC (hx : Bueno x) : Lands x ((rango x)^30) (anchoC x) := by
  obtain ⟨hp,t,ht,ha⟩ := hx
  have hl := altura (positive hp t) ht
  have h3 := Real.log_natCast_nonneg (advance x t)
  have h4 := abs_le.mp (clock_error (ha t le_rfl))
  refine ⟨clock x t, by rwa [ordinary], ?_, ?_⟩
  · unfold anchoC
    exact abs_le.mpr (by constructor <;> linarith only [hl,h3,h4])
  intro i hi
  obtain ⟨hu,hb⟩ := follows_time hp hi ha
  unfold anchoC
  exact ⟨hu,by linarith only [hb,Real.log_natCast_nonneg (rango x)]⟩

theorem serieC : Summable (costeQ (fun x => ¬Lands x ((rango x)^30) (anchoC x))) := by
  exact suma_subconjunto (fun _ h hu => h (pasaC hu)) serie

end
#print axioms regular_step
#print axioms follows_time
#print axioms altura
#print axioms pasaC
#print axioms serieC
end Ritmo
