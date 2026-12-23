import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Codex B · Cerrar con racionales los logaritmos de 2 y 3.
   Se usan dos cocientes muy próximos a uno cuyas combinaciones
   enteras dan ambos logaritmos. -/
namespace CodexBLogaritmosDelMapa
open Real
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem a :
    13551033378355417815532535364/10^30 ≤ 12*log 3-19*log 2 ∧
    12*log 3-19*log 2 ≤ 13551033378355417815532535365/10^30 := by
  have h := sum_range_sub_log_div_le
    (x:=(7153:ℝ)/1055729) (by norm_num) 7
  rw [abs_le,abs_of_pos (by norm_num : 0<(7153:ℝ)/1055729),
    show (1+(7153:ℝ)/1055729)/(1-7153/1055729)=3^12/2^19 by norm_num,
    log_div (by positivity) (by positivity),log_pow,log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem b :
    52116001139014018361630787052/10^30 ≤ 8*log 2-5*log 3 ∧
    8*log 2-5*log 3 ≤ 52116001139014018361630787053/10^30 := by
  have h := sum_range_sub_log_div_le
    (x:=(13:ℝ)/499) (by norm_num) 10
  rw [abs_le,abs_of_pos (by norm_num : 0<(13:ℝ)/499),
    show (1+(13:ℝ)/499)/(1-13/499)=2^8/3^5 by norm_num,
    log_div (by positivity) (by positivity),log_pow,log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem dos : 6931471805599453094172321214/10^28 ≤ log 2 ∧
    log 2 ≤ 6931471805599453094172321215/10^28 := by
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem tres : 10986122886681096913952452369/10^28 ≤ log 3 ∧
    log 3 ≤ 10986122886681096913952452370/10^28 := by
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

end CodexBLogaritmosDelMapa
#print axioms CodexBLogaritmosDelMapa.a
#print axioms CodexBLogaritmosDelMapa.b
#print axioms CodexBLogaritmosDelMapa.dos
#print axioms CodexBLogaritmosDelMapa.tres
