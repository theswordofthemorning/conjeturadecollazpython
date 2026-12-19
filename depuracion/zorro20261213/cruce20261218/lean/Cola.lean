import CorteLey

/-!
  De la estimación uniforme de descenso a la medida de clases.
  El exponente de cada altura se calcula antes de tomar el límite de N.
-/
namespace Raices
open Finset Filter Topology CollatzLocal Auditoria IgualdadIdentitaria
open scoped Classical

theorem positivo_c {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < collatz^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change 0 < (if collatz^[j] x % 2 = 0 then collatz^[j] x / 2 else 3*collatz^[j] x+1)
    split <;> omega

theorem inicio_positivo {x m : ℕ} (h : Identicos x m) (hm : 0 < m) : 0<x := by
  by_contra! e
  obtain ⟨i,j,hij⟩ := identicos.mp h
  have he : collatz^[i] x = 0 := by
    clear hij
    induction i with
    | zero => exact Nat.eq_zero_of_le_zero e
    | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
  exact (positivo_c hm j).ne' (hij.symm.trans he)

theorem nunca_baja {x m : ℕ} (hm : Minimo m) (h : Identicos x m) (j : ℕ) :
    m ≤ collatz^[j] x :=
  hm.2 _ (positivo_c (inicio_positivo h hm.1) j)
    (identicos_trans (identicos_symm h) (identicos.mpr ⟨j,0,rfl⟩))

theorem muestra (k N : ℕ) :
    2^k * #{x ∈ range N | Color (fun m => altura k ≤ m) x} ≤ N := by
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (evasion k N)
  intro x hx
  obtain ⟨a,m,hm,b,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨a,inicio_positivo e hm.1,fun j => b.trans (nunca_baja hm e j)⟩

theorem cola_masa (k : ℕ) :
    ley (fun m => altura k ≤ m) ≤ 1/(2:ℝ)^k := by
  let F (m : ℕ) := altura k ≤ m
  refine le_of_tendsto (limite F 1 0 (by decide)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  simp only [one_mul,add_zero]
  rw [div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<N) (by positivity),one_mul, mul_comm]
  exact_mod_cast muestra k N

theorem error_corte (F : ℕ → Prop) {k H : ℕ} (h : altura k ≤ H) :
    0 ≤ ley F - ley (fun m => F m ∧ m < H) ∧
    ley F - ley (fun m => F m ∧ m < H) ≤ 1/(2:ℝ)^k := by
  have e := separar F (· < H)
  rw [sub_eq_iff_eq_add'.mpr e]
  exact ⟨no_neg _,(mon fun _ _ v => h.trans (le_of_not_gt v.2)).trans (cola_masa _)⟩

#print axioms muestra
#print axioms cola_masa
#print axioms error_corte
end Raices
