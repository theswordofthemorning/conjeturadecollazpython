/- Cotas de los logaritmos por la serie de la tangente hiperbólica inversa. -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Camaleonas
open Real Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem log_tres_medios :
    405465108108164381978013115464349136571990/10^42 ≤ log (3/2) ∧
    log (3/2) ≤ 405465108108164381978013115464349136571991/10^42 := by
  have hl := sum_range_le_log_div (x:=1/5) (by norm_num) (by norm_num) 32
  have hu := log_div_le_sum_range_add (x:=1/5) (by norm_num) (by norm_num) 32
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith

theorem log_cuatro_tercios :
    287682072451780927439219005993827431503509/10^42 ≤ log (4/3) ∧
    log (4/3) ≤ 287682072451780927439219005993827431503510/10^42 := by
  have hl := sum_range_le_log_div (x:=1/7) (by norm_num) (by norm_num) 26
  have hu := log_div_le_sum_range_add (x:=1/7) (by norm_num) (by norm_num) 26
  norm_num [sum_range_succ] at hl hu
  constructor <;> linarith

theorem bandas_log :
    693147180559945309417232121458176568075499/10^42 ≤ log 2 ∧
    log 2 ≤ 693147180559945309417232121458176568075501/10^42 ∧
    1098612288668109691395245236922525704647489/10^42 ≤ log 3 ∧
    log 3 ≤ 1098612288668109691395245236922525704647492/10^42 := by
  have h1 := log_tres_medios
  have h2 := log_cuatro_tercios
  have h3 : log (3/2) + log (4/3) = log 2 := by
    rw [←Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h4 : log (3/2) + log 2 = log 3 := by
    rw [←Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨ha,hb⟩ := h1
  obtain ⟨hc,hd⟩ := h2
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

#print axioms bandas_log
end Camaleonas
