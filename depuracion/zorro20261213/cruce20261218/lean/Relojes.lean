import PorDebajo

/-!
  Dos calendarios enteros, expresados sólo con los bits de x.
  No se estima el error en la ventana crítica.
-/
namespace Lector
open Filter Topology CollatzLocal CollatzLocal.Power

def largo (x : ℕ) := (72283 * (Nat.log 2 x + 1) + 9999) / 10000
def breve (x : ℕ) := 72282 * Nat.log 2 x / 10000
def doble (x : ℕ) := Nat.log 2 (Nat.log 2 x)

theorem crece_bit : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n : ℕ)] with x hx
  exact Nat.le_log_of_pow_le (by decide) hx

theorem crece_doble : Tendsto doble atTop atTop := crece_bit.comp crece_bit

theorem basta : Superior largo := by
  refine ⟨0.000001,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
  have h : Real.log x ≤ ((Nat.log 2 x:ℝ)+1)*Real.log 2 := by
    have u := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hx)
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) x).le)
    push_cast at u
    rw [Real.log_pow] at u
    push_cast at u
    exact u
  have a : 72283*((Nat.log 2 x : ℝ)+1) ≤ 10000*largo x := by
    exact_mod_cast (show 72283*(Nat.log 2 x+1) ≤ 10000*largo x by unfold largo; omega)
  have h0 : 0 < ((Nat.log 2 x:ℝ)+1) := by positivity
  linarith only [h,a,h0, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0.le,
    mul_le_mul_of_nonneg_right speed_bounds.1 (Nat.cast_nonneg (α:=ℝ) (largo x))]

theorem binaria {n : ℕ} (hn : 30 ≤ n) : 1000000*(20+3*n) ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ]; omega

theorem antes : Inferior breve doble doble := by
  refine ⟨0.000001,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ),crece_doble.eventually (eventually_ge_atTop 30)]
    with x hx hd
  have hl : 0 < Nat.log 2 x := Nat.le_log_of_pow_le (by decide : 1<(2:ℕ))
    (show 2^1 ≤ x by omega)
  have h : (Nat.log 2 x:ℝ)*Real.log 2 ≤ Real.log x := by
    have u := Real.log_le_log (by positivity : (0:ℝ) < ((2:ℕ)^(Nat.log 2 x):ℕ))
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_log_le_self 2 (show x≠0 by omega)))
    push_cast at u
    rw [Real.log_pow] at u
    exact u
  have c : 1000000*(20+3*(doble x:ℝ)) ≤ Nat.log 2 x := by
    exact_mod_cast (binaria hd).trans (Nat.pow_log_le_self 2 hl.ne')
  have a : 10000*(breve x:ℝ) ≤ 72282*Nat.log 2 x := by
    exact_mod_cast (show 10000*breve x ≤ 72282*Nat.log 2 x by unfold breve; omega)
  have us : speed ≤ 0.09589404 := by
    unfold speed
    rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]
  linarith only [h,c,a,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)),
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : 0 ≤ 20+(doble x:ℝ)+2*doble x),
    mul_le_mul_of_nonneg_right us (Nat.cast_nonneg (α:=ℝ) (breve x))]

#print axioms crece_doble
#print axioms basta
#print axioms antes
end Lector
