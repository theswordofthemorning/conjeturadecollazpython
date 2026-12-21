import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace UmbralVariable
open Finset Real
noncomputable section

variable {i j n : ℕ} {B : ℝ} {x a q h p : ℕ → ℝ}

/-- Desde cada índice se puede saltar a alguno posterior pagando a lo
sumo p en el origen. Basta cobrar todos los orígenes una sola vez. -/
theorem recorrido {i : ℕ} (hp : ∀ i < n, 0 ≤ p i)
    (hs : ∀ i < n, ∃ j, i < j ∧ j ≤ n ∧ h j - h i ≤ p i)
    (hi : i ≤ n) :
    h n - h i + ∑ k ∈ range i, p k ≤ ∑ k ∈ range n, p k := by
  by_cases he : i = n
  · subst i; simp
  have ht : i < n := by omega
  obtain ⟨j, hij, hj, hji⟩ := hs i ht
  have hr := recorrido hp hs hj
  have hm : ∑ k ∈ range (i+1), p k ≤ ∑ k ∈ range j, p k := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hij)
    intro k hk _
    exact hp k (lt_of_lt_of_le (mem_range.mp hk) hj)
  rw [sum_range_succ] at hm
  linarith only [hr,hji,hm]
termination_by n-i
decreasing_by omega

/-- Exceso tras transportar el valor desplazado a la escala de partida. -/
def exceso (x a q : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (x j-a j)/q j*q i-(x i-a i)

def umbral (x a q : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if h : i < n then max 0 ((Ioc i n).inf' (nonempty_Ioc.mpr h) (exceso x a q i))
  else 0

theorem positivo : 0 ≤ umbral x a q n i := by
  unfold umbral
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem filtro (hi : i < j) (hj : j ≤ n) :
    umbral x a q n i ≤ max 0 (exceso x a q i j) := by
  rw [umbral,dite_eq_left (lt_of_lt_of_le hi hj)]
  exact max_le_max le_rfl (inf'_le _ (mem_Ioc.mpr ⟨hi,hj⟩))

theorem bloque (hi : i < n)
    (hx : ∀ k ≤ n, B < x k) (ha : ∀ k ≤ n, a k ≤ B)
    (hq : ∀ k ≤ n, 0 < q k) :
    ∃ j, i < j ∧ j ≤ n ∧
      log ((x j-a j)/q j) - log ((x i-a i)/q i) ≤ umbral x a q n i / (x i - B) := by
  obtain ⟨j,hj,hmin⟩ :=
    exists_mem_eq_inf' (nonempty_Ioc.mpr hi) (exceso x a q i)
  obtain ⟨hij,hjn⟩ := mem_Ioc.mp hj
  refine ⟨j,hij,hjn,?_⟩
  have px (k : ℕ) (hk : k ≤ n) : 0 < x k-a k :=
    sub_pos.mpr (lt_of_le_of_lt (ha k hk) (hx k hk))
  have qi := hq i hi.le
  have xi := px i hi.le
  have u := div_pos xi qi
  have v := div_pos (px j hjn) (hq j hjn)
  have hcost : exceso x a q i j ≤ umbral x a q n i := by
    rw [umbral,dite_eq_left hi,hmin]
    exact le_max_right _ _
  rw [← log_div v.ne' u.ne']
  refine (log_le_sub_one_of_pos (div_pos v u)).trans ?_
  calc
    _ = exceso x a q i j/(x i-a i) := by
      unfold exceso
      rw [div_div_eq_mul_div, sub_div _ (x i - a i),div_self xi.ne']
    _ ≤ umbral x a q n i/(x i-a i) := div_le_div_of_nonneg_right hcost xi.le
    _ ≤ _ := div_le_div_of_nonneg_left positivo (sub_pos.mpr (hx i hi.le))
        (sub_le_sub_left (ha i hi.le) _)

/-- La cota admite un desplazamiento distinto en cada sitio y cualquier
sucesión positiva de ganancias acumuladas normalizada en el origen. -/
theorem producto (hn : q 0 = 1)
    (hx : ∀ k ≤ n, B < x k) (ha : ∀ k ≤ n, a k ≤ B)
    (h0 : 0 ≤ a 0) (hq : ∀ k ≤ n, 0 < q k) :
    log (x n) - log (q n) - log (x 0) ≤ B / (x n - B) +
        ∑ i ∈ range n, umbral x a q n i / (x i - B) := by
  have pose (k : ℕ) (hk : k ≤ n) : 0 < x k - a k :=
    sub_pos.mpr (lt_of_le_of_lt (ha k hk) (hx k hk))
  have hk : 0 ≤ B := h0.trans (ha 0 (Nat.zero_le n))
  have r := recorrido (p := fun i => umbral x a q n i/(x i-B))
    (h := fun i => log ((x i-a i)/q i))
    (fun i hi => div_nonneg positivo (sub_pos.mpr (hx i hi.le)).le)
    (fun _ hi => bloque hi hx ha hq) (Nat.zero_le n)
  rw [hn,div_one,sum_range_zero,add_zero,log_div (pose n le_rfl).ne' (hq n le_rfl).ne'] at r
  have lt := hx n le_rfl
  have pos := sub_pos.mpr lt
  have g := log_le_sub_one_of_pos (div_pos (hk.trans_lt lt) pos)
  rw [log_div (hk.trans_lt lt).ne' pos.ne'] at g
  have aux : x n/(x n-B)-1 = B/(x n-B) := by
    rw [← div_self pos.ne',← sub_div]
    ring
  rw [aux] at g
  have u := log_le_log pos (sub_le_sub_left (ha n le_rfl) (x n))
  have v := log_le_log (pose 0 (Nat.zero_le n)) (sub_le_self (x 0) h0)
  linarith only [r,g,u,v]

end
end UmbralVariable

#print axioms UmbralVariable.recorrido
#print axioms UmbralVariable.filtro
#print axioms UmbralVariable.bloque
#print axioms UmbralVariable.producto
