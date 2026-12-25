import CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite

/- Codex B · R2154 · Avocetas. El núcleo excluye los visitantes
hasta 167 de cada plantilla. El mínimo de cinco reglas con fecha
propia hasta uno vale aun si se omite cualquier prefijo finito. -/
namespace CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso
open Salidas (iterar)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (exacta repite)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre)
open CodexBAvocetasElIntervaloPasaAlNucleo (libre)
open CodexBAvocetasSepararUnCatalogoEnTresListas (Cubre sitio Alguna)
open CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas (junta una)
open CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres (Excepcion cinco)
open CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite (X origen rangos datos simple triple)

set_option maxHeartbeats 90000000
set_option maxRecDepth 65536

variable {i n x D U : ℕ}

theorem corte (e : i<5) : Libre (origen i) 1 167 := by
  apply libre (datos e).1 (datos e).2.2.2.2.2.2.2
  interval_cases i <;> decide +kernel

theorem alguna (h : Unica x D U) : Alguna x D U :=
  ⟨0,by simpa only [sitio,mul_zero,add_zero] using h⟩

theorem tres (h : ∀j<3,Unica (sitio x D U j) D (U+1)) : Cubre x D U 3 := by
  have a (j : ℕ) (l : j<3) := una (alguna (h j l)) (by decide : 0<1)
  exact junta (by decide : 1+1+1≤3) (a 0 (by decide)) (a 1 (by decide)) (a 2 (by decide))

theorem fallo (e : i<5) : ¬Alguna (origen i) 1 105 := by
  rintro ⟨q,g⟩
  have f := (datos e).1
  exact (exacta (D:=1) f rangos.2.1).mp
    ((repite (D:=1) f rangos.2.1 q).mp g) (corte e)

theorem minimo (e : i<5) : Cubre (origen i) 1 104 n ↔ 5≤n := by
  have f : Excepcion (origen i) 1 104 0 := by
    simpa only [Excepcion,sitio,mul_zero,add_zero] using fallo e
  apply cinco (by decide : 0<3) f
  · simp only [sitio,mul_zero,add_zero]
    apply tres
    intro r l
    have s : sitio (origen i) 1 105 r=X i (3*r) := by
      unfold sitio X modulo
      ring
    rw [s]
    exact triple e l
  intro r l a
  exact alguna (simple e (by omega) l)

end CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso
#print axioms CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso.corte
#print axioms CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso.alguna
#print axioms CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso.tres
#print axioms CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso.fallo
#print axioms CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso.minimo
