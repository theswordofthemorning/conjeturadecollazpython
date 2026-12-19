module

public import Level.Count.Tree.Range
public import Level.Descent.Landings.Landing
import all Level.Descent.Base.Time
import all Level.Descent.Base.PassagePath
import all Level.Count.Tree.Union

/-!
  Exponemos tres consecuencias mediante las pruebas privadas originales
  de Banthia, sin sustituir la composición de las dos fechas.
-/
public section
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow Gate Passage Five
open CollatzPosDens.Level.FixedTime

theorem precio_doble {L D r : ℕ} {P τ x : ℝ} (hP : 0 ≤ P) (hτ : 0 ≤ τ)
    (hsum : P + τ = Real.logb 2 x)
    (hlen : (L : ℝ) ≤ P + L3 * D + 1)
    (hbudget : ClockBudget P τ r ((D : ℝ) - L / 2)) :
    ((D + r : ℕ) : ℝ) ≤ 3.47606 * Real.log x ∧
    ((L + D : ℕ) : ℝ) + (τ + 3 * (r : ℝ)) ≤ 10.42818 * Real.log x :=
  ratio_clocks hP hτ hsum hlen hbudget

theorem previas {t b : ℕ} {w : BWord} (ht : 2 * b + 1 < t)
    (hl : w.getLast? = some true) (hv : BValid (t : ℚ) w) (ho : boff w ≤ 1)
    {i : ℕ} (hi : i < ones w) : b < collatzAccel^[i] (clockSrc t w) :=
  iterate_high ht hl hv ho hi

theorem inyecta {t : ℕ} (ht : 0<t) (hs : ¬TPeriodic t)
    {V : Finset BWord} (hV : ∀ v ∈ V, BValid (t : ℚ) v) :
    Set.InjOn (clockSrc t) (V : Set BWord) :=
  visit_injective ht hs hV

#print axioms precio_doble
#print axioms previas
#print axioms inyecta
end Ratón.Tronco
end
