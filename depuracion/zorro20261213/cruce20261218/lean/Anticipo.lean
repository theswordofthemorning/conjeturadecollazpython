import Descuentos

/-!
  A partir de la separación trial las trayectorias no pueden coincidir
  durante el tramo usado para la bonificación de las parejas.
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple Finset
variable {g : ℕ} {s t : ℝ} {p q : Pt}

theorem anticipa (hg : g < gap p q) : survive g p q = 1 := by
  induction g generalizing p q with
  | zero =>
    refine survive_zero ?_
    rintro rfl
    simp [gap] at hg
  | succ g ih =>
    have a := ih (p:=adv 0 p) (q:=adv 0 q) (by have := gap_step p q 0; omega)
    have b := ih (p:=adv 1 p) (q:=adv 1 q) (by have := gap_step p q 1; omega)
    linarith only [a,b,survive_step g p q]

theorem anticipo_total (h : trial ≤ gap p q) : future p q = trial := by
  unfold future
  rw [sum_congr rfl (fun _ hi => anticipa ((mem_range.mp hi).trans_le h))]
  simp

theorem cubierto (h : Escala s t) (p q : Pt) :
    (trial:ℝ)-future p q ≤ (trial:ℝ)*2^trial*t^gap p q := by
  have ht := (rango h).2.2.1
  rcases lt_or_ge (gap p q) trial with hl|hl
  · have t1 : 1 ≤ 2*t := by linarith only [h.bajo,h.paso]
    have hu := one_le_pow₀ (n:=gap p q) t1
    rw [mul_pow] at hu
    have hi : (1:ℝ) ≤ 2^trial*t^gap p q := hu.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl.le) (by positivity))
    rw [mul_assoc]
    exact (sub_le_self _ (future_nonneg p q)).trans (le_mul_of_one_le_right (by positivity) hi)
  rw [anticipo_total hl,sub_self]
  positivity

theorem anticipo_simetrico (p q : Pt) : future p q=future q p := by
  unfold future survive
  simp only [eq_comm (a:=walk _ _ p) (b:=walk _ _ q)]

theorem reloj_simetrico (p q : Pt) : clock p q=clock q p := by
  by_cases he : p.1=q.1
  · have hz : gap p q = 0 := by unfold gap Nat.dist; omega
    rw [clock_zero hz,clock_zero ((gap_swap _ _).trans hz)]
  unfold clock
  rw [gap_swap p q]
  split <;> split <;> first | rfl | omega

#print axioms anticipa
#print axioms cubierto
#print axioms anticipo_simetrico
#print axioms reloj_simetrico
end TresPistas
