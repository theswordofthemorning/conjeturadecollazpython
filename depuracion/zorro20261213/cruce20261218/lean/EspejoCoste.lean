import Level.Descent.Density.Energy

/-!
  En los intervalos de precisión de Banthia se emparejan los recuentos
  d y H−d. Los dos términos de orden 5 se pagan a su coste conjunto.
  Se usan únicamente headLen, radius y counts de LateBandsWindow.
-/
namespace Capas.Energia
open Finset CollatzLocal.Descent CollatzLocal.Five.LateBands
open CollatzPosDens.Level.FixedTime

variable {m n d : ℕ}

theorem par {a u : ℝ} (ha : 0 < a) (hu : |u| ≤ 0.107*a) :
    (1000/(a-u))^5 + (1000/(a+u))^5 ≤ 2*1.19*(1000/a)^5 := by
  have hs := abs_le.mp hu
  have h₁ : 0<a-u := by linarith
  have h₂ : 0<a+u := by linarith
  have hsq : u^2 ≤ 0.011449*a^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at h
    linarith
  have hq : u^4 ≤ 0.000131079601*a^4 := by
    have h := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    linarith
  have hp : (a+u)^5+(a-u)^5 ≤ 2.231*a^5 := by
    linarith only [mul_le_mul_of_nonneg_left hsq (pow_nonneg ha.le 3),
      mul_le_mul_of_nonneg_left hq ha.le, pow_pos ha 5]
  have hd : (0.988551*a^2)^5 ≤ (a-u)^5*(a+u)^5 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [div_pow,div_pow,div_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ha.le 5),hd, pow_pos ha 10]

theorem radio (hn : 92000 ≤ n) : 2 * radius n ≤ headLen n := by
  have hh : (92000 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 2*(radius n : ℝ) ≤ headLen n := by
    linarith only [hh,(headLen_bounds n).1,cut_radius hn]
  exact_mod_cast ht

theorem refleja (hn : 92000 ≤ n) (hd : d ∈ counts n) :
    headLen n-d ∈ counts n ∧ d ≤ headLen n := by
  have h := radio hn
  simp only [counts,mem_Icc,winLo,winHi] at hd ⊢
  omega

theorem parejas {f : ℕ → ℝ} (hn : 92000 ≤ n) :
    ∑ d ∈ counts n, f (headLen n-d) = ∑ d ∈ counts n, f d := by
  refine sum_bij' (fun d _ => headLen n-d) (fun d _ => headLen n-d)
    (fun _ h => (refleja hn h).1) (fun _ h => (refleja hn h).1) ?_ ?_ (by intros; rfl)
  · intro d hd
    exact Nat.sub_sub_self (refleja hn hd).2
  · intro d hd
    exact Nat.sub_sub_self (refleja hn hd).2

theorem termino (hn : 92000 ≤ n) (hw : n ≤ m + 5000) (hd : d ∈ counts n) :
    (1000 / ((m+1-d : ℕ) : ℝ))^5 + (1000 / ((m+1-(headLen n-d) : ℕ) : ℝ))^5 ≤
      2*1.19*(1000 / (0.2075 * ((n : ℝ)-24100)))^5 := by
  have hh : (92000 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : (n : ℝ) ≤ m + 5000 := by exact_mod_cast hw
  let a := (m : ℝ)+1-headLen n/2
  let u := (d : ℝ)-headLen n/2
  have ha : 0.2075*((n : ℝ)-24100) ≤ a := by
    unfold a
    linarith only [hg,(headLen_bounds n).2]
  have hu : |u| ≤ 0.107*a := by
    have nr := radio hn
    have g := hd
    simp only [counts,mem_Icc,winHi,winLo] at g
    have l : (headLen n : ℝ) ≤ 2*d + 2*radius n := by
      exact_mod_cast (show headLen n ≤ 2*d + 2*radius n by omega)
    have r : 2*(d : ℝ) ≤ headLen n + 2*radius n := by
      exact_mod_cast (show 2*d ≤ headLen n + 2*radius n by omega)
    unfold u
    rw [abs_le]
    constructor <;> linarith only [hh,ha,cut_radius hn,l,r]
  have ht := refleja hn hd
  have h := cut_gap hn hw hd
  have g := cut_gap hn hw ht.1
  have f : ((m+1-d : ℕ) : ℝ) = a-u := by
    rw [Nat.cast_sub (by omega : d ≤ m+1)]
    unfold a u
    push_cast
    ring
  have e : ((m+1-(headLen n-d) : ℕ) : ℝ) = a+u := by
    rw [Nat.cast_sub (by omega : headLen n-d ≤ m+1),Nat.cast_sub ht.2]
    unfold a u
    push_cast
    ring
  rw [f,e]
  have b : 0 < 0.2075*((n : ℝ)-24100) := by linarith
  have c : 0 < a := by linarith
  refine (par c hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num)
      b ha) 5) (by norm_num))

#print axioms par
#print axioms parejas
#print axioms termino
end Capas.Energia
