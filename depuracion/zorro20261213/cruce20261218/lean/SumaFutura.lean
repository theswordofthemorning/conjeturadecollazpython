import PesoFuturo

/-!
  La probabilidad se agota en los átomos. Para la cola sigue
  sirviendo el coste de descenso con un corte fijo.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000
open Auditoria

theorem disjuntas (hp : CommonDensity F p) (hq : CommonDensity G q)
    (hd : ∀ x, F x → ¬G x) : CommonDensity (fun x => F x ∨ G x) (p+q) := by
  intro u r hu
  refine ((hp u r hu).add (hq u r hu)).congr' (Eventually.of_forall fun N => ?_)
  have hh : Disjoint ((range N).filter fun i => F (u*i+r))
      ((range N).filter fun i => G (u*i+r)) :=
    disjoint_left.mpr fun i hi hj => hd _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
  dsimp only
  rw [← add_div,← Nat.cast_add,← card_union_of_disjoint hh]
  congr 3
  ext i
  simp only [mem_union,mem_filter,and_or_left]

theorem finita (S : Finset ℕ) : CommonDensity (fun x => minimo x∈S) (∑ b∈S,peso b) := by
  induction S using Finset.induction_on with
  | empty =>
    intro u r hu
    simp
  | @insert a S ha ih =>
    rw [sum_insert ha]
    have h := disjuntas (fijo a) ih (by
      intro x he h
      rw [he] at h
      exact ha h)
    simpa only [mem_insert] using h

theorem preserva (hS : ∀ b∈S, b<H) : After H (fun x => minimo x∈S) := by
  intro x hx
  dsimp only
  constructor
  · intro hy
    have h := estable _ x ((hS _ hy).trans_le hx)
    rwa [h.mp rfl]
  intro hy
  have h := estable _ x ((hS _ hy).trans_le hx)
  rwa [h.mpr rfl]

theorem moviles (S : Finset ℕ) :
    Longitud.Todas (fun x => minimo x∈S) (∑ b∈S,peso b) := by
  refine Longitud.progresiones (M:=S.sup id+1) (preserva ?_) (finita S)
  exact fun b hb => Nat.lt_succ_of_le (le_sup (f:=id) hb)

theorem maximo (hp : CommonDensity F p) : p ≤ 1 := by
  apply le_of_tendsto (hp 1 0 (by decide))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  rw [div_le_iff₀ (by positivity),one_mul]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))

theorem cotada (S : Finset ℕ) : ∑ b∈S,peso b ≤ 1 := maximo (finita S)

theorem excedente (k : ℕ) : 1 - (∑ b∈range (altura k),peso b) ≤ 1/(2:ℝ)^k := by
  apply le_of_tendsto (negativa (finita (range (altura k))) 1 0 (by decide))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  simp only [one_mul,add_zero,mem_range,not_lt]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  have he : 2^k * #{x∈range N | altura k≤minimo x} ≤ N := by
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (evasion k N)
    intro x hx
    obtain ⟨hi,hg⟩ := mem_filter.mp hx
    have hp : 0<altura k := by unfold altura; positivity
    exact mem_filter.mpr ⟨hi,(hp.trans_le hg).trans_le (partida x),fun j => hg.trans (baja x j)⟩
  exact_mod_cast he

theorem total : HasSum peso 1 := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/(1-a)) (by norm_num : (1:ℝ)<2)
    have e : 1/(2:ℝ)^k < 1-a := by
      rw [div_lt_iff₀ (by positivity),mul_comm]
      exact (div_lt_iff₀ (sub_pos.mpr ha)).mp hk
    filter_upwards [eventually_ge_atTop (range (altura k))] with S hs
    exact lt_of_lt_of_le (by linarith only [e,excedente k] : a < ∑ b∈range (altura k),peso b)
      (sum_le_sum_of_subset_of_nonneg hs fun b _ _ => nn b)
  exact fun _ ha => Eventually.of_forall fun _ => (cotada _).trans_lt ha

#print axioms finita
#print axioms moviles
#print axioms excedente
#print axioms total
end
end Futuro
