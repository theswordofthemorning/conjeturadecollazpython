import CodexBAvocetasElArbolSeDetienePorAltura

/- Codex B · R2135 · Avocetas. El centro del padre 424603 no
recibe una visita desde abajo en los primeros cuarenta pasos del
socio hacia el destino de fecha veintitrés. -/
namespace CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte
open Salidas (iterar)
open CodexBAvocetasElArbolSeDetienePorAltura (visita libre)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (Rango exacta repite)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica modulo)

def base : ℕ := 1247745374875
def X (t : ℕ) := base+modulo 23 11*t

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
theorem reloj : Rango 17 11 ∧ borde 40<base ∧ borde 41<base ∧
    iterar 23 base=2134297173476 ∧ modulo 23 11=1486016741376 := by
  unfold Rango
  decide +kernel

theorem veto : Libre base 23 40 := by
  apply libre
  rw [reloj.2.2.2.1]
  decide +kernel

theorem ninguna (t : ℕ) : ¬Unica (X t) 23 11 := by
  intro u
  have p : borde (23+17)<base := reloj.2.1
  exact (exacta p reloj.1).mp ((repite p reloj.1 t).mp u) veto

theorem padre (t : ℕ) : (X t)%589824=424603 := by
  obtain ⟨s,e⟩ := (show 589824 ∣ modulo 23 11 by decide +kernel)
  rw [X,e,mul_assoc,Nat.add_mul_mod_self_left]
  decide +kernel

end CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte
#print axioms CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte.reloj
#print axioms CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte.veto
#print axioms CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte.ninguna
#print axioms CodexBAvocetasCuatroMilSetecientosQuinceNodosParaElPrimerCorte.padre
