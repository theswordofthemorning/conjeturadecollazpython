import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Lemas de conteo independientes de la fórmula de Collatz. Una reunión admite
dos tiempos distintos. Un «primero» es el índice mínimo de su componente
de reunión en una progresión, sin imponer que sea mínimo entre los naturales.
-/
namespace Auditoria
open Finset Filter Topology
open scoped Classical

def SeUnen (f : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∃ a b : ℕ, f^[a] x = f^[b] y

def Progresion (u r t : ℕ) := u * t + r

def Anterior (f : ℕ → ℕ) (u r t : ℕ) : Prop :=
  ∃ s < t, SeUnen f (Progresion u r t) (Progresion u r s)

noncomputable def primeros (f : ℕ → ℕ) (u r N : ℕ) :=
  (range N).filter (fun t => ¬Anterior f u r t)

noncomputable def evitan (f : ℕ → ℕ) (B X : ℕ) :=
  (range X).filter (fun x => 0 < x ∧ ∀ j : ℕ, B ≤ f^[j] x)

variable {f : ℕ → ℕ} {u r x y z : ℕ}

theorem SeUnen.simetria (h : SeUnen f x y) : SeUnen f y x := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨b,a,hab.symm⟩

theorem SeUnen.transita (h : SeUnen f x y) (h' : SeUnen f y z) : SeUnen f x z := by
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨c,d,hcd⟩ := h'
  refine ⟨c+a,b+d,?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hab, ← hcd,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm c b]

/-- Entre los primeros de una progresión, cada valor menor que B puede
recibir a lo sumo uno. Los demás son inicios que nunca bajan de B. -/
theorem reparto (f : ℕ → ℕ) (hr : 0 < r) (hu : r < u) (N B : ℕ) :
    #(primeros f u r N) ≤ B + #(evitan f B (u*N)) := by
  let S := primeros f u r N
  let entra := fun i => ∃ j : ℕ, f^[j] (Progresion u r i) < B
  let P := S.filter entra
  let Q := S.filter (fun i => ¬ entra i)
  have ht : ∀ i ∈ P, ∃ v < B, ∃ j : ℕ, f^[j] (Progresion u r i) = v := by
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    exact ⟨_,hj,j,rfl⟩
  choose! v hv hj using ht
  have hP : #P ≤ #(range B) := by
    apply card_le_card_of_injOn v
    · exact fun i hi => mem_range.mpr (hv i hi)
    intro i hi k hk e
    have hn : ¬ Anterior f u r i := (mem_filter.mp (mem_filter.mp hi).1).2
    have hm : ¬ Anterior f u r k := (mem_filter.mp (mem_filter.mp hk).1).2
    obtain ⟨a,ha⟩ := hj i hi
    obtain ⟨b,hb⟩ := hj k hk
    have h : SeUnen f (Progresion u r i) (Progresion u r k) :=
      ⟨a,b,ha.trans (e.trans hb.symm)⟩
    rcases lt_trichotomy i k with hlt|he|hgt
    · exact (hm ⟨i,hlt,h.simetria⟩).elim
    · exact he
    · exact (hn ⟨k,hgt,h⟩).elim
  have hQ : #Q ≤ #(evitan f B (u*N)) := by
    apply card_le_card_of_injOn (Progresion u r)
    · intro i hi
      obtain ⟨hs,hn⟩ := mem_filter.mp hi
      have hiN : i < N := mem_range.mp (mem_filter.mp hs).1
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩
      · have h := Nat.mul_le_mul_left u (show i+1 ≤ N from hiN)
        rw [Nat.mul_add, Nat.mul_one] at h
        unfold Progresion
        omega
      · unfold Progresion
        omega
      · exact fun j => le_of_not_gt fun h => hn ⟨j,h⟩
    · intro i _ k _ e
      exact Nat.mul_left_cancel (hr.trans hu) (Nat.add_right_cancel e)
  rw [card_range] at hP
  have eq : #P + #Q = #S := card_filter_add_card_filter_not (s := S) entra
  exact eq.ge.trans (Nat.add_le_add hP hQ)

/-- Una cota uniforme para cada altura da una cota finita dentro de cada familia. -/
theorem cuenta {B : ℕ → ℕ}
    (h : ∀ k X, 2^k * #(evitan f (B k) X) ≤ X)
    (hr : 0 < r) (hu : r < u) (N k : ℕ) :
    2^k * #(primeros f u r N) ≤ 2^k * B k + u*N := by
  refine (Nat.mul_le_mul_left _ (reparto f hr hu N (B k))).trans ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (h k (u*N)) _

theorem densidad_cero {B : ℕ → ℕ}
    (h : ∀ k X, 2^k * #(evitan f (B k) X) ≤ X)
    (hr : 0 < r) (hu : r < u) :
    Tendsto (fun N : ℕ => (#(primeros f u r N) : ℝ) / N) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun N =>
    ha.trans_le (by positivity), fun ε he => ?_⟩
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((u:ℝ)/(ε/2)) (by norm_num : (1:ℝ) < 2)
  have hh : (u:ℝ) < (2:ℝ)^k * (ε/2) := (div_lt_iff₀ (by positivity)).mp hk
  have lim : Tendsto (fun N : ℕ => (B k : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_order.mp lim).2 (ε/2) (by positivity)] with N hn hB
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have bound : (2:ℝ)^k * #(primeros f u r N) ≤ (2:ℝ)^k * B k + (u:ℝ)*N := by
    exact_mod_cast cuenta h hr hu N k
  apply (div_lt_iff₀ hp).mpr
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^k by positivity)
  apply bound.trans_lt
  have h₁ := mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp hB) (show (0:ℝ) < 2^k by positivity)
  have h₂ := mul_lt_mul_of_pos_right hh hp
  linarith only [h₁,h₂]

theorem densidad_uno {B : ℕ → ℕ}
    (h : ∀ k X, 2^k * #(evitan f (B k) X) ≤ X)
    (hr : 0 < r) (hu : r < u) :
    Tendsto (fun N : ℕ => ((#{i ∈ range N | Anterior f u r i}) : ℝ) / N) atTop (𝓝 1) := by
  have hl := (densidad_cero h hr hu).const_sub (1:ℝ)
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hs : (#{i ∈ range N | Anterior f u r i}) + #(primeros f u r N) = N := by
    unfold primeros
    have e := card_filter_add_card_filter_not (s := range N) (fun i => Anterior f u r i)
    rw [card_range] at e
    exact e
  have he : ((#{i ∈ range N | Anterior f u r i}) : ℝ) + #(primeros f u r N) = N := by
    exact_mod_cast hs
  rw [eq_div_iff hp.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [he]

/-- Si toda órbita positiva se junta con alguna de la progresión, basta
que los índices positivos tengan un socio anterior dentro de ella. -/
theorem unica_componente
    (toca : ∀ x, 0 < x → ∃ i, SeUnen f x (Progresion u r i))
    (anterior : ∀ i, 0 < i → Anterior f u r i) :
    ∀ x, 0 < x → SeUnen f x r := by
  have aux : ∀ i, SeUnen f (Progresion u r i) r := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases Nat.eq_zero_or_pos i with h0 | hp
      · subst i
        exact ⟨0,0,by simp [Progresion]⟩
      · obtain ⟨s,hs,h⟩ := anterior i hp
        exact h.transita (ih s hs)
  intro x hx
  obtain ⟨i,hi⟩ := toca x hx
  exact hi.transita (aux i)

end Auditoria
