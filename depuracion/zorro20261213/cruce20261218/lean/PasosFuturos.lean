module
public import Level.Descent.Landings.Runs
import all Level.Descent.Base.PassageEscape
import all Level.Descent.Landings.Moment

/-!
  Se exponen las consecuencias usadas de PassageEscape y Moment,
  ambas de R. Banthia. Las dos fechas se mantienen explícitas.
-/
public section
namespace Futuro
open Finset CollatzLocal CollatzLocal.Passage CollatzLocal.Ceiling CollatzLocal.Gate
variable {x y b N : ℕ}

theorem eleva (hx : Odd x) (i : ℕ) :
    ∃ k : ℕ, i ≤ k ∧ collatz^[k] x = collatzAccel^[i] x := lift_time hx i

theorem marca (h : y ∈ arrivals b N) :
    y ∈ band N ∧ (∀ j : ℕ, b ≤ collatz^[j] y) ∧ ∃ i : ℕ, collatz^[i] y = b :=
  arrived_at h

theorem unica (S : Finset ℕ) (y N T : ℕ) :
    (∑ b ∈ S, if y ∈ arrivals b N then b else 0) ≤ observed y T := one_mark S y N T

#print axioms eleva
#print axioms marca
#print axioms unica
end Futuro
end
