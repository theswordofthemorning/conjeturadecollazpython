/- Con Lean 4.34.1 y los archivos fijados en VERIFICACION_ABC.md. -/
import OAI.NumberTheory.ABC.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import UnParRozier

namespace UnParRozier
open OAI.NumberTheory.ABC TresUnos

theorem radical_acotado {a b k l : ℕ} (ha : 0 < a) (hb : 0 < b) :
    radical (1 * (3^k*a) * (2^l*b)) ≤ 6*(a*b) := by
  have hsub : (1 * (3^k*a) * (2^l*b)).primeFactors ⊆ (6*(a*b)).primeFactors := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.one_mul] at hd
    apply h.mem_primeFactors _ (by positivity)
    rw [show 6 = 3*2 by decide, h.dvd_mul, h.dvd_mul, h.dvd_mul]
    rcases h.dvd_mul.mp hd with hx|hx
    · rcases h.dvd_mul.mp hx with hx|hx
      · exact Or.inl (Or.inl (h.dvd_of_dvd_pow hx))
      · exact Or.inr (Or.inl hx)
    · rcases h.dvd_mul.mp hx with hx|hx
      · exact Or.inl (Or.inr (h.dvd_of_dvd_pow hx))
      · exact Or.inr (Or.inr hx)
  exact Nat.le_of_dvd (by positivity) (dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd _))

theorem auxiliar (habc : Conjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ j n : ℕ, 0 < n → n < 2^j → peso j n + 1 = j →
      (2:ℝ)^j ≤ K * n * (6 * 3^j)^ε := by
  obtain ⟨M,hM,hm⟩ := habc ε hε
  refine ⟨12*M, by positivity, ?_⟩
  intro j n hn ht hs
  obtain ⟨k,l,a,b,rfl,hl,ha,hb⟩ := terna hs
  obtain ⟨hu,hv,hw⟩ := tamanos ht hl ha hb
  have hr := radical_acotado (k:=k) (l:=l) hu hv
  have h := hm 1 (3^k*a) (2^l*b) (by decide) (by positivity) (by positivity)
    (by rw [Nat.add_comm, hb]) (Nat.coprime_one_left _)
  let R := radical (1 * (3^k*a) * (2^l*b))
  have hr₁ : (R:ℝ) ≤ 6*((a:ℝ)*b) := by exact_mod_cast hr
  have hr₂ : (R:ℝ) ≤ 6*(3:ℝ)^(k+l) := by
    exact_mod_cast hr.trans (Nat.mul_le_mul_left 6 hw)
  have h₁ := Real.rpow_le_rpow (Nat.cast_nonneg R) hr₂ hε.le
  have h₂ := mul_le_mul hr₁ h₁ (by positivity) (by positivity)
  have h₃ : (2:ℝ)^l*b ≤ M * (6*(a*b:ℝ) * (6*3^(k+l))^ε) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Real.rpow_add_of_nonneg (Nat.cast_nonneg R) (by norm_num) hε.le,Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₂ hM.le)
  have h₄ : (2:ℝ)^k*a ≤ 2*n := by
    exact_mod_cast (show 2^k*a ≤ 2*n by omega)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < b)
  calc
    _ = (2:ℝ)^k*(2^l*b) := by rw [pow_add, mul_assoc]
    _ ≤ 2^k*(M * (6*(a*b:ℝ) * (6*3^(k+l))^ε)) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = 6*M*(2^k*a)*(6*3^(k+l))^ε*b := by ring
    _ ≤ 6*M*(2*n)*(6*3^(k+l))^ε*b := by gcongr
    _ = _ := by ring

/-- Teorema 2.1 de Rozier para el atajo T. -/
theorem desde_abc (habc : Conjecture) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j n : ℕ, 2 ≤ j → 0 < n → n < 2^j → peso j n + 1 = j →
      K * (2:ℝ)^((1-δ)*j) ≤ n := by
  obtain ⟨M,hM,hm⟩ := auxiliar habc (show 0 < δ/2 by positivity)
  refine ⟨(M * 6^(δ/2))⁻¹, by positivity, ?_⟩
  intro j n _ hn ht hs
  have h₁ : ((3:ℝ)^j)^(δ/2) ≤ (2:ℝ)^(δ*j) := by
    calc
      _ ≤ ((2^2:ℝ)^j)^(δ/2) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2:ℝ)^(δ*j) := by
        rw [← pow_mul, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
        push_cast
        congr 1
        ring
  have h₂ := hm j n hn ht hs
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h₂
  rw [inv_mul_le_iff₀ (by positivity), sub_mul, one_mul,
    Real.rpow_sub (by norm_num), Real.rpow_natCast, div_le_iff₀ (by positivity)]
  apply h₂.trans
  calc
    _ ≤ M*n*(6^(δ/2)*(2:ℝ)^(δ*j)) := by gcongr
    _ = _ := by ring

#print axioms desde_abc

end UnParRozier
