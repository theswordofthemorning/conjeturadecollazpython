import Fibras

/-!
  Se usa el testigo de chosen_cut (Banthia) donde aún consta la fecha.
  Así se puede transportar una barrera distinta sin redondear a 312j.
-/
namespace Fibras
open Finset CollatzLocal.Power CollatzLocal.Descent CollatzLocal.Slide
open CollatzLocal.Rival
variable {H z m : ℕ} {S : Finset ℕ}

noncomputable def r : ℝ := 387/400
noncomputable def factor : ℝ := 4*r^42

theorem razones : 0 < r ∧ r < 1 ∧ 0 < factor ∧ factor < 1 := by
  norm_num [factor,r]

theorem peso (h : ∀ y ∈ S, 2^m ≤ y ∧ Above 27 43 (Nat.log 2 y) y) :
    harm S ≤ r^m / (1-r) := by
  let u := S.sup (Nat.log 2) + 1
  have hg (y : ℕ) (hy : y ∈ S) : Nat.log 2 y ∈ Ico m u :=
    mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) (h y hy).1, Nat.lt_succ_of_le (le_sup hy)⟩
  rw [harm_groups _ hg]
  refine le_trans ?_ (geometric_cost (p:=27) (q:=43) (a:=27/16) (r:=r)
    (by decide) (by norm_num) razones.1 razones.2.1 (by norm_num [r]) m u)
  refine sum_le_sum fun n _ => one_rank ?_
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact ⟨lt_of_lt_of_le (by positivity) (h x hx).1,he,he ▸ (h x hx).2⟩

theorem reparto (hm : 312 ≤ m)
    (h : ∀ x ∈ S, ∃ z, 2^m ≤ z ∧ Above 27 43 (Nat.log 2 z) z ∧ Tracks H x z) :
    harm S ≤ (256*(H:ℝ))^2 * 49 * (r^m / (1-r)) := by
  classical
  choose! f hf ha ht using h
  let V := S.image f
  have hv (x : ℕ) (hx : x ∈ S) : f x ∈ V := mem_image_of_mem _ hx
  have he (z : ℕ) (hz : z ∈ V) : 2^m ≤ z ∧ Above 27 43 (Nat.log 2 z) z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨hf _ hx,ha _ hx⟩
  rw [harm_groups _ hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (peso he) (by positivity :
    0 ≤ (256*(H:ℝ))^2 * 49))
  rw [harm,mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hl : 2350 ≤ z :=
    le_trans (by decide : 2350 ≤ 2^12)
      ((Nat.pow_le_pow_right (by decide) (show 12 ≤ m by omega)).trans (he _ hz).1)
  rw [mul_assoc,mul_one_div]
  refine receptor hl ?_
  intro x hx
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  rw [←e]
  exact ht x hx

set_option exponentiation.threshold 1024 in
theorem coste (hm : 312 ≤ m) (hh : 0 < H)
    (h : ∀ x ∈ S, x < 2^H ∧ Stays (2^m) (256*H) x) :
    harm S ≤ (256*(H:ℝ))^2 * 49 * (r^m / (1-r)) := by
  refine reparto hm ?_
  intro x hx
  obtain ⟨hu,hs⟩ := h x hx
  have ha : Stays (2^(312*1)) (256*H) x := fun i hi =>
    (Nat.pow_le_pow_right (by decide) (by simpa using hm : 312*1 ≤ m)).trans (hs i hi)
  obtain ⟨t,ht,_,hb,hc⟩ := chosen_cut hu hh ha (.inl rfl) (by decide)
  exact ⟨_,hs t ht,hb,hc⟩

#print axioms razones
#print axioms peso
#print axioms reparto
#print axioms coste
end Fibras
