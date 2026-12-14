/- La masa de un intervalo depende de su posición inicial.
   Se usan ambas comparaciones telescópicas con el logaritmo. -/
import UmbralHuecos
namespace Camaleonas.Huecos
open Finset Real
variable {z : ℕ}

theorem entre_log (hz : 0<z) (n : ℕ) :
    log ((z:ℝ)+n)-log z≤masa z n ∧
    masa (z+1) n ≤ log ((z:ℝ)+n)-log z := by
  induction n with
  | zero => simp [masa,suma]
  | succ n ih =>
    let t := (z:ℝ)+n
    have ht : 0<t := by unfold t; positivity
    have hu : 0<t+1 := by positivity
    have ha : log (t+1)-log t≤1/t := by
      rw [←log_div hu.ne' ht.ne']
      have := log_le_sub_one_of_pos (div_pos hu ht)
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    have hb : 1/(t+1)≤log (t+1)-log t := by
      have hh := log_le_sub_one_of_pos (div_pos ht hu)
      rw [log_div ht.ne' hu.ne'] at hh
      have hw : t/(t+1)-1= -(1/(t+1)) := by field_simp; ring
      rw [hw] at hh
      linarith
    have he (u : ℕ) : masa u (n+1)=masa u n+1/((u:ℝ)+n) := by
      unfold masa suma; rw [sum_range_succ]
    rw [he,he]
    push_cast
    rw [←add_assoc (z:ℝ),add_right_comm (z:ℝ) 1]
    change log (t+1)-log z≤masa z n+1/t ∧ masa (z+1) n+1/(t+1)≤log (t+1)-log z
    unfold t at *
    constructor <;> linarith [ih.1,ih.2]

noncomputable def tramo (z : ℕ) (u : ℕ × ℕ) :=
  log ((z:ℝ)+u.1+u.2) - log ((z:ℝ)+u.1)

theorem intervalo (hz : 0<z) (u : ℕ × ℕ) :
    valor (z+1) (Ico u.1 (u.1+u.2))≤tramo z u := by
  have he := (entre_log (show 0<z+u.1 by omega) u.2).2
  have hi := sum_range_add_sum_Ico (fun t : ℕ => 1/(((z+1:ℕ):ℝ)+t))
    (Nat.le_add_right u.1 u.2)
  have hv := suma_partir (z+1) u.1 u.2 (fun _ => 1)
  unfold suma at hv
  rw [hv,show z+1+u.1=z+u.1+1 by omega] at hi
  rw [valor,tramo,add_left_cancel hi]
  unfold masa suma at he
  push_cast at he ⊢
  exact he

#print axioms entre_log
#print axioms intervalo
end Camaleonas.Huecos
