import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PandasFuga

theorem limite_con_margen (R : ℕ → ℝ) (n ξ b : ℝ) (hn : 0 < n)
    (hl : Filter.Tendsto R Filter.atTop (nhds ξ))
    (h : ∀ k, R k ≤ n*b) (hb : b < 19/16) : ξ < (19/16)*n := by
  have hu : ξ ≤ n*b := le_of_tendsto' hl h
  calc ξ ≤ n*b := hu
       _ < n*(19/16) := mul_lt_mul_of_pos_left hb hn
       _ = _ := mul_comm _ _

theorem resto_relativo (x ξ P : ℝ) (h : ξ * P < (19/16)*x) :
    ξ*P-x < (3/16)*x := by linarith

end PandasFuga

#print axioms PandasFuga.limite_con_margen
#print axioms PandasFuga.resto_relativo
