import UmbralCorto
import Arranque846
import Saltos
import Level.Count.AllSizes
import Level.Count.Tree.TreeNewCertificate

/-!
  Cierre de las hipótesis. Se utilizan las mismas pruebas de perfiles
  y paquetes que en CuentaCompleta y la comprobación de las 6561 filas
  de Banthia. No se supone que toda órbita llegue a uno.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Five CollatzLocal.Narrow CollatzLocal.Narrow.LiftReplay
open CollatzLocal.Narrow.PowerLocal CollatzPosDens Finset

theorem tabla_valida : ∃ v, Etiquetas v :=
  pesas (p:=NewPack.packedValues)
    (by simpa only [Batch.digit,pow_zero,Nat.div_one] using NewPack.tip_test)
    NewTree.covered.span.all

theorem datos : Datos := by
  have hp := (PowerLocal.lower.short.join
    (Bridge.strideEight TwinClaim.eight PowerPath.longFamily (@PowerGuard.outer39))).early
  have h := Relax.profile hp
  obtain ⟨G,F,hg,hG,loss,good⟩ :=
    select600_of_profiles h.primitive Trace.arc_cover Delayed.rows h.offers
  have h₀ := Reloj.salida398 hg hG loss rfl Optimized.audit398
    (Optimized.law398 G (by decide)) (Optimized.law398 F (by decide))
  obtain ⟨v,hv⟩ := tabla_valida
  exact ⟨v,hv,F,Flexible.salida h₀,fun y hy => (good y hy).2⟩

theorem entrada {b B N : ℕ} (ho : Odd b) (hb : b≤B) (hu : ¬3 ∣ b)
    (hn : 2^841393*B≤N) :
    ∃ A : Finset ℕ, (∀ n∈A, N<3*n ∧ n<N ∧ Odd n ∧ Gate.Enters B b n) ∧
      N ≤ 2^424738*B*A.card := datos.umbral ho hb hu hn

theorem suelo {b N : ℕ} (ho : Odd b) (hu : ¬3 ∣ b) (hb : Piso b)
    (hn : 2^840164*b≤N) :
    ∃ A : Finset ℕ, (∀ n∈A, Meta False b b N n) ∧ N ≤ 2^423509*b*A.card :=
  datos.visitar ho hu hb hn

#print axioms tabla_valida
#print axioms datos
#print axioms entrada
#print axioms suelo
end Ratón.Tronco
