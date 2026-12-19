import Ocupacion

/-!
  Ratón y Leonas. Reutilización de attempt y bonus y adaptación de
  cost_step de Rahil Banthia en Level/Descent/Coupling/FairTail.lean
  (licencia Apache-2.0). Se guarda un pago M en cada empate de
  recuentos aún sin reunión. El resto de pasos ya tiene coste positivo.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple
set_option exponentiation.threshold 20000
variable {p q : Pt} {x : ℝ} {M : ℕ} {f : ℕ → ℝ}

theorem rescate (hp : 0 ≤ v x p) (hq : 0 ≤ v x q)
    (hz : gap p q = 0) (hu : size x p q ≤ 2^40) :
    1 ≤ 2^trial * (1-survive trial p q) := by
  have he : p.1 = q.1 := by unfold gap Nat.dist at hz; omega
  have hh {z : ℝ} (h : 0 ≤ z) (h' : Real.sqrt z ≤ 2^40) : z ≤ 2^(2*40) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    rw [Real.sq_sqrt h,←pow_mul] at hsq
    exact hsq
  have h1 : v x p ≤ 2^(2*40) := hh hp (by
    unfold size at hu; linarith only [hu,Real.sqrt_nonneg (v x q)])
  have h2 : v x q ≤ 2^(2*40) := hh hq (by
    unfold size at hu; linarith only [hu,Real.sqrt_nonneg (v x p)])
  have hpair : PairBound := short_pairs holding fee_sum
  obtain ⟨r,hr,hm⟩ := hpair (by decide : 0 < 40) (by rw [he]) hp h1 hq h2
  exact survive_drop hr hm

private lemma bonus (M : ℕ) (hd : p ≠ q) :
    2^(trial+26) * (M:ℝ) * future (adv 0 p) (adv 0 q) +
    2^(trial+26) * (M:ℝ) * future (adv 1 p) (adv 1 q) +
    2^27 * (M:ℝ) * (2^trial * (1-survive trial p q)) =
    2 * (2^(trial+26) * (M:ℝ) * future p q) := by
  rw [pow_add (2:ℝ) trial 26]
  linarith only [congrArg (fun z : ℝ => 2^trial * 2^26 * (M:ℝ) * z) (future_step hd)]

theorem empate (hM : 0 < M) (hf : Curve M f)
    (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) (hd : p ≠ q) (hz : gap p q = 0) :
    cost M f (root x 0) (adv 0 p) (adv 0 q) + cost M f (root x 1) (adv 1 p) (adv 1 q)
      + 2*M ≤ 2 * cost M f x p q := by
  have he := extra_step M hp hq
  unfold extra at he
  have hb := bonus M hd
  have hn := mul_nonneg (show 0 ≤ 2^27 * (M:ℝ) by positivity)
    (mul_nonneg (show (0:ℝ) ≤ 2^trial by positivity) (sub_nonneg.mpr (survive_le trial p q)))
  unfold cost
  have ha := score_small hM hf hz 0
  have ha' := score_small hM hf hz 1
  have hs : 0 ≤ Couple.score M f p q := (show 0 ≤ (M:ℝ)*gap p q by positivity).trans
    ((hf.low _).trans (score_bounds M f p q).1)
  have h0 : disc (gap p q) = 1 := by simp [hz,disc]
  rw [h0] at he ⊢
  by_cases hu : size x p q ≤ 2^40
  · have hlarge := mul_le_mul_of_nonneg_left (rescate hp hq hz hu)
      (by positivity : 0 ≤ 2^27 * (M:ℝ))
    have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (size_nonneg x p q)
    linarith only [ha,ha',he,hs,hb,hlarge,Nat.cast_nonneg (α:=ℝ) M,hpos]
  · have hlarge := mul_le_mul_of_nonneg_left (not_le.mp hu).le (Nat.cast_nonneg (α := ℝ) M)
    linarith only [ha,ha',he,hs,hb,hn,Nat.cast_nonneg (α:=ℝ) M,hlarge]

#print axioms rescate
#print axioms empate
end Parejas
