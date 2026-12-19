import Recuento
import Level.Count.AllSizes

/-!
  Adaptación de la unión de Banthia en Level/Count/Main/JoinedCount.lean
  (véanse banthia/NOTICE y banthia/LICENSE). Se usan sus seis certificados
  de entrada, las leyes locales y el árbol principal. El arranque, la
  propagación y el recuento del último tramo se sustituyen por los de Ratón.
-/
namespace Ratón.Flexible
open CollatzLocal CollatzLocal.Five CollatzLocal.Narrow CollatzLocal.Narrow.LiftReplay
open CollatzLocal.Narrow.PowerLocal CollatzPosDens Finset

theorem fuerte : ∀ N ≥ 512, N ≤ 2 ^ 405924 * (clockBand N).card := by
  have hp := (PowerLocal.lower.short.join
    (Bridge.strideEight TwinClaim.eight PowerPath.longFamily (@PowerGuard.outer39))).early
  have h := Relax.profile hp
  obtain ⟨G, F, hg, hG, loss, good⟩ :=
    select600_of_profiles h.primitive Trace.arc_cover Delayed.rows h.offers
  exact recuento hg hG loss rfl Optimized.audit398 (Optimized.law398 G (by decide))
    (Optimized.law398 F (by decide)) NewTree.certificate (fun y hy => (good y hy).2)

theorem todos (N : ℕ) :
    ⌊(1 / 2 ^ (405924 : ℕ) : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      (∃ j ≤ ⌊(10.42818:ℝ)*Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3*x+1)^[j] n = 1) ∧
      ∃ k ≤ ⌊(3.47606:ℝ)*Real.log n⌋₊,
        (fun x : ℕ => (3*x+1) / 2 ^ padicValNat 2 (3*x+1))^[k] n = 1} :=
  suelo fuerte N

theorem clase_de_uno : 3 ≤ (2:ℝ)^405924 * Raices.atomo 1 := al_uno fuerte

#print axioms fuerte
#print axioms todos
#print axioms clase_de_uno
end Ratón.Flexible
