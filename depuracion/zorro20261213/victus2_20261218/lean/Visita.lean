import Blancos

/-! El conjunto de quienes visitan a en el mapa con atajo T.
Su indicador sólo puede cambiar en el paso que sale de a. -/
namespace Auditoria.Paso
open CollatzLocal CollatzPosDens.Level.FixedTime

def Pasa (a n : ℕ) : Prop := ∃ i : ℕ, tmap^[i] n = a

variable {a n b i : ℕ}

lemma paso_T (h : n ≠ a) : Pasa a (tmap n) ↔ Pasa a n := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1, by rw [Function.iterate_succ_apply,hk]⟩
  · rintro ⟨_|k,hk⟩
    · exact (h hk).elim
    · exact ⟨k,by rwa [Function.iterate_succ_apply] at hk⟩

lemma paso_C (h : a < n) : Pasa a (collatz n) ↔ Pasa a n := by
  rw [← paso_T h.ne']
  by_cases par : n%2=0
  · simp [collatz,tmap,par]
  · rw [← paso_T (show collatz n ≠ a by simp [collatz,par]; omega)]
    have e : tmap (collatz n) = tmap n := by
      unfold tmap collatz
      split_ifs <;> omega
    rw [e]

lemma llegada (he : collatz^[i] n=b) (ht : ∀ j < i, a < collatz^[j] n) :
    Pasa a n ↔ Pasa a b := by
  induction i generalizing n with
  | zero => rw [← he]; rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply] at he
    rw [← paso_C (show a < n from ht 0 (by omega))]
    refine ih he fun j hj => ?_
    simpa only [Function.iterate_succ_apply] using ht (j+1) (by omega)

lemma paso_repetido (h : ∀ j < i, tmap^[j] n ≠ a) :
    Pasa a (tmap^[i] n) ↔ Pasa a n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',paso_T (h i (by omega))]
    exact ih fun j hj => h j (by omega)

lemma desde_uno (ha : 2 < a) : ¬ Pasa a 1 := by
  rintro ⟨i,h⟩
  have t : tmap^[i] 1 = 1 ∨ tmap^[i] 1 = 2 := by
    clear h
    induction i with
    | zero => left; rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e|e <;> rw [e] <;> decide
  omega

lemma desde_cinco (ha : 8 < a) : ¬ Pasa a 5 := by
  have j : ∀ k < 4, tmap^[k] 5 ≠ a := by
    intro k hk
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h|h <;> subst k
    · change 5 ≠ a; omega
    · change 8 ≠ a; omega
    · change 4 ≠ a; omega
    · change 2 ≠ a; omega
  rw [← paso_repetido j]
  exact desde_uno (by omega)

lemma escalera (v k : ℕ) (h : 2^k*v < a) (init : ¬ Pasa a v) :
    ¬ Pasa a (2^k*v) := by
  induction k with
  | zero => simpa using init
  | succ k ih =>
    rw [← paso_T h.ne]
    have e : 2^(k+1)*v = 2*(2^k*v) := by ring
    rw [e] at h ⊢
    have t (x : ℕ) : tmap (2*x) = x := by simp [tmap]
    rw [t]
    exact ih (by omega)

theorem testigo (ha : 8 < a) :
    ∃ b : ℕ, b ≤ a ∧ a < 2*b ∧ ¬3 ∣ b ∧ ¬ Pasa a b := by
  let k := Nat.log 2 a
  have h : 2^k ≤ a := Nat.pow_log_le_self _ (by omega)
  have h' : a < 2^k*2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a |>.trans_le
    (le_of_eq (pow_succ 2 k))
  have hu (j : ℕ) : ¬3 ∣ 2^j :=
    fun e => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow e)
  rcases h.eq_or_lt with e|e
  · have hk : 3 ≤ k := by
      by_contra! hl
      have hh : 2^k ≤ 2^3 := Nat.pow_le_pow_right (by decide) hl.le
      omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
    rw [hs,pow_add] at e
    refine ⟨2^s*5,by omega,by omega,?_,escalera _ _ (by omega) (desde_cinco ha)⟩
    exact fun h5 => (Nat.prime_three.dvd_mul.mp h5).elim (hu s) (by decide)
  · refine ⟨2^k,h,by omega,hu k,?_⟩
    simpa only [mul_one] using escalera 1 k (by omega) (desde_uno (by omega : 2 < a))

#print axioms testigo
end Auditoria.Paso
