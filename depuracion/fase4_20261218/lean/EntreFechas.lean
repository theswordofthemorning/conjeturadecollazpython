import FechasDeControl

namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

/-- Constantes comunes para una fase y una de sus cuatro partes. -/
theorem parte {r : ℕ} (h : Datos) (hu : x%3 ≠ 0) (hf : High x)
    (hc : c < 431166034846567)
    (hd : ∃ i, oddCount x i ≤ c + m*4300088629776831 + t ∧ D x i ≤ D x 0 - ↑(m*8) - s)
    (hw : oddCount x j ≤ c + m*4300088629776831 + t)
    (hl : c + m*4300088629776831 + r ≤ oddCount x j)
    (hn : (4300088629776831:ℝ) * (beta + eps * ((t:ℝ)-r) - s)
      + 8*(431166034846567+(r:ℝ)) ≤ 8334000000000000) :
    4300088629776831 * (b x j - b x 0) + 8 * oddCount x j < 8334000000000000 := by
  have hb := propaga h hu hf hd hw
  have hc' : (c:ℝ) < 431166034846567 := by exact_mod_cast hc
  have hw' : (c:ℝ) + m*4300088629776831 + r ≤ (oddCount x j:ℝ) := by exact_mod_cast hl
  push_cast at hb
  unfold eps at hb hn
  linarith only [hb,hc',hw',hn,lower hu hf 0]

theorem divide (he : c ≤ n) :
    ∃ m : ℕ, c + m*4300088629776831 ≤ n ∧
      n ≤ c + m*4300088629776831 + 4300088629776831 := by
  let q : ℕ := 4300088629776831
  have u := Nat.mod_add_div (n-c) q
  have v := Nat.mod_lt (n-c) (by decide : 0 < q)
  rw [Nat.mul_comm] at u
  refine ⟨(n-c)/q,?_⟩
  change c + (n-c)/q*q ≤ n ∧ n ≤ c + (n-c)/q*q + q
  omega

theorem reparte {a b c d e : ℕ} {R : Prop} (h₀ : a ≤ n) (h₁ : n ≤ e)
    (f : a ≤ n → n ≤ b → R) (g : b ≤ n → n ≤ c → R)
    (u : c ≤ n → n ≤ d → R) (v : d ≤ n → n ≤ e → R) : R := by
  rcases le_total n b with h|h
  · exact f h₀ h
  rcases le_total n c with k|k
  · exact g h k
  rcases le_total n d with l|l
  · exact u k l
  exact v l h₁

theorem intervalo (h : Datos) (hu : x%3 ≠ 0) (hf : High x)
    (hc : c < 431166034846567)
    (hr : ∀ m : ℕ, Ready x (D x 0 - ↑(m*8)) (c + m*4300088629776831))
    (hmin : c + m*4300088629776831 ≤ oddCount x j)
    (hmax : oddCount x j ≤ c + m*4300088629776831 + 4300088629776831) :
    4300088629776831 * (b x j - b x 0) + 8 * oddCount x j < 8334000000000000 := by
  apply reparte (b := c + m*4300088629776831 + 1100000005500136)
    (c := c + m*4300088629776831 + 1650000005500136)
    (d := c + m*4300088629776831 + 2200000005500136)
    (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) hmin) hmax
  · intro h_inf h_sup
    exact parte (s := 2) (t := 1100000005500136) (r := 0) h hu hf hc (intermedia (s := 2) h hu hf (hr m) (by decide))
      h_sup h_inf (by norm_num [beta,eps])
  · intro h_inf h_sup
    exact parte (s := 3) (t := 1650000005500136) (r := 1100000005500136) h hu hf hc
      (intermedia (s := 3) h hu hf (hr m) (by decide))
      h_sup h_inf (by norm_num [beta,eps])
  · intro h_inf h_sup
    exact parte (s := 4) (t := 2200000005500136) (r := 1650000005500136) h hu hf hc
      (intermedia (s := 4) h hu hf (hr m) (by decide))
      h_sup h_inf (by norm_num [beta,eps])
  intro h_inf h_sup
  have hz := (hr (m+1)).2
  rw [Nat.succ_mul,Nat.succ_mul,Nat.cast_add,← sub_sub,← Nat.add_assoc] at hz
  exact parte (t := 4300088629776831) (r := 2200000005500136) (s := 8) h hu hf hc hz
    h_sup h_inf (by norm_num [beta,eps])

theorem entero (h : Datos) (ha : Collatz.ReturnChecks) (hu : x%3 ≠ 0)
    (hf : High x) (ht : Tall x) (j : ℕ) :
    4300088629776831 * (b x j - b x 0) + 8 * oddCount x j < 8334000000000000 := by
  obtain ⟨c,hc,hr⟩ := ocho h ha hu hf ht
  by_cases he : oddCount x j < c
  · have hw : (oddCount x j:ℝ) < 431166034846567 := by exact_mod_cast he.trans hc
    have hb := upper h hu hf (Nat.zero_le j)
    unfold beta at hb
    linarith only [hw,hb,lower hu hf 0]
  obtain ⟨m,hmin,hmax⟩ := divide (le_of_not_gt he)
  exact intervalo h hu hf hc hr hmin hmax

end
end CotaAbierta

#print axioms CotaAbierta.parte
#print axioms CotaAbierta.divide
#print axioms CotaAbierta.intervalo
#print axioms CotaAbierta.entero
