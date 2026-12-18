import Frontera
/-!
La equivalencia Casi significa que los desacuerdos tienen peso armónico
finito cuando los dos colores son binarios. Se conserva al sustituir
una progresión afín no constante y al reunir un número finito de progresiones.
-/
namespace Auditoria
open Finset
noncomputable section
def Casi (f g : ℕ → ℝ) : Prop :=
  Summable fun v : ℕ => |f v - g v| / (v + (1:ℝ))

namespace Casi
variable {f g h : ℕ → ℝ}
theorem exacta (e : ∀ n, f n = g n) : Casi f g := by
  simp [Casi,e]
theorem simetria (s : Casi f g) : Casi g f := by
  unfold Casi at *
  exact s.congr fun _ => by rw [abs_sub_comm]
theorem cadena (s : Casi f g) (t : Casi g h) : Casi f h := by
  unfold Casi at *
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (s.add t)
  intro i
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub_le ..) (by positivity)

theorem restricta {u : ℕ} (s : Casi f g) (hu : 0 < u) (r : ℕ) :
    Casi (fun n => f (u*n+r)) (fun n => g (u*n+r)) := by
  have hi : Function.Injective fun n => u*n+r :=
    fun _ _ e => Nat.mul_left_cancel hu (Nat.add_right_cancel e)
  unfold Casi at *
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((s.comp_injective hi).mul_left ((u:ℝ)+r+1))
  intro n
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,
     mul_comm ((u:ℝ)+r+1) _,mul_comm _ |f (u*n+r)-g (u*n+r)|]
  have he : ((u*n+r:ℕ):ℝ) + 1 ≤ ((u:ℝ)+r+1)*(n+1) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) r]
  nlinarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (f (u*n+r)-g (u*n+r)))]

theorem reunir {m : ℕ} (hm : 0 < m)
    (s : ∀ r < m, Casi (fun n => f (m*n+r)) (fun n => g (m*n+r))) :
    Casi f g := by
  let w : ℕ → ℝ := fun n => |f n-g n| / (n+(1:ℝ))
  let z : ℕ → ℕ → ℝ := fun r n => if n%m = r then w n else 0
  have ht : ∀ r ∈ range m, Summable (z r) := by
    intro r hr
    have hrr := mem_range.mp hr
    have hi : Function.Injective fun n => m*n+r :=
      fun _ _ e => Nat.mul_left_cancel hm (Nat.add_right_cancel e)
    have hz : ∀ n ∉ Set.range (fun n => m*n+r), z r n = 0 := by
      intro n hn
      have hh : n%m ≠ r := fun e => hn ⟨n/m, by rw [←e]; exact Nat.div_add_mod _ _⟩
      simp [z,hh]
    refine (hi.summable_iff hz).mp ?_
    refine Summable.of_nonneg_of_le ?_ ?_ (s r hrr)
    · intro n
      simp only [Function.comp_apply,z,w]
      split <;> positivity
    · intro n
      simp only [Function.comp_apply,z,w]
      split
      · refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
        exact add_le_add_left (Nat.cast_le.mpr
          ((Nat.le_mul_of_pos_left n hm).trans (Nat.le_add_right _ _))) _
      · positivity
  refine (summable_sum ht).congr fun n => ?_
  exact sum_ite_eq_of_mem (range m) (n%m) (fun _ => w n) (mem_range.mpr (Nat.mod_lt n hm))

end Casi
#print axioms Casi.reunir
#print axioms Casi.restricta
end
end Auditoria
