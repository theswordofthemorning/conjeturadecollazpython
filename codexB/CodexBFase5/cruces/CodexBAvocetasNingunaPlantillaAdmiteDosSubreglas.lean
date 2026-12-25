import CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes

/- Codex B · R2143 · Avocetas. Cinco verificaciones por intervalos
excluyen toda cita con retraso inferior a 84 cuando el plazo del
origen es uno. Incluyen todas las colas de cada progresión. -/
namespace CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas
open Salidas (iterar)
open CodexBAvocetasElIntervaloPasaAlNucleo (hay libre)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre antes)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (exacta repite)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica modulo)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita)
open CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres (Subregla)
open CodexBAvocetasDosSubprogresionesSiempreDejanUnResto (trito fuera)
open CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes (origen X datos rango)

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
variable {i j k d a b u v : ℕ}

theorem corte (e : i<5) : Libre (origen i) 1 83 := by
  apply libre (datos e).2.2.2.1 (datos e).2.2.2.2.2
  interval_cases i <;> decide +kernel

theorem ninguna (e : i<5) (t : ℕ) : ¬Unica (X i t) 1 52 := by
  intro g
  have l := (datos e).2.2.2.1
  exact (exacta l rango).mp ((repite l rango t).mp g) (corte e)

theorem demora (e : i<5) (t : ℕ) (l : d≤1) (h : k≤d+83) :
    ¬Cita (X i t) d k := by
  have f := (datos e).2.2.1.trans_le (Nat.le_add_right _ (modulo 1 52*t))
  exact antes (K:=83)
    (CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.libre f rango (ninguna e t)) l h

theorem dos (e : i<5) (p : 0<a) (q : 0<b)
    (f : Subregla (X i u) 1 52 a) (g : Subregla (X i v) 1 52 b) :
    ∃r<3,∀t m n : ℕ,r+3*t≠u+a*m ∧ r+3*t≠v+b*n :=
  fuera (trito p (ninguna e u) f) (trito q (ninguna e v) g) u v

end CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas
#print axioms CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas.corte
#print axioms CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas.ninguna
#print axioms CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas.demora
#print axioms CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas.dos
