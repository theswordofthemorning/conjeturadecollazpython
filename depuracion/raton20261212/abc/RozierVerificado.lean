/- Cierre de la hipótesis con los módulos de la revisión fijada. -/
import OAI.NumberTheory.ABC.Main
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.FiniteObstruction
import RozierDesdeABC

namespace UnParRozier
open OAI.NumberTheory.ABC TresUnos

theorem un_par (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j n : ℕ, 2 ≤ j → 0 < n → n < 2^j → peso j n + 1 = j →
      K * (2:ℝ)^((1-δ)*j) ≤ n :=
  desde_abc (Rational.reduction finite_obstruction) δ hδ

#print OAI.NumberTheory.ABC.radical
#print OAI.NumberTheory.ABC.Conjecture
#print axioms OAI.NumberTheory.ABC.abc
#print axioms OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
#print axioms un_par
#print un_par

end UnParRozier
