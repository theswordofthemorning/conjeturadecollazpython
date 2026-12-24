import CodexBAvocetasUnPlazoUniformeSiFallaElCertificado

/- Codex B · R1891 · Avocetas. O se certifican simultáneamente todos los períodos mínimos o un mismo reloj del rival sirve para cualquier pérdida acotada con largo suficiente. -/
namespace CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso siguiente Ras limite)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial existe_inicial)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso fecha)
open CodexBAvocetasElRelojDeLasDiferenciasAdmisibles (Activa inferior compatible)
open CodexBAvocetasSiLlegaAntesSeLeeLaDiferenciaMasUno (peso_temprano)
open CodexBAvocetasUnCambioEnElUltimoDigitoObligaAlPeriodo (Repite multiplo)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)
open CodexBAvocetasCuandoLaUltimaFechaPuedeSerUnDescenso (mejor_cero)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo minimo_periodo)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura Atajo divide)
open CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa (baja sube incompatibles resultado)
open CodexBAvocetasUnaVentanaDePesoMinimoReproduceLaRamaInversa (Record Guia extremo)
open CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro (gana)
open CodexBAvocetasTodaLaRamaPuedeLeerseEnUnaVentanaAcotada (registros)
open CodexBAvocetasUnPlazoUniformeSiFallaElCertificado (plazo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
variable {α β γ θ ω : ℚ}

def Exactos := ∀D K p,Comun D K p ↔ periodo D K∣p
def Plazos (H : ℕ) := ∀k : ℕ,0<k → ∃D M,∀d, M≤d → ∀n,1<n → ∀ω,9*ω≤(k:ℚ) →
    En (d+1) ω n → Dentro n D H
def SinAtajo := ∀H,Dura H
def ConAtajo := ∃H,Atajo H

theorem bifurca : SinAtajo ∨ ConAtajo := by
  by_cases a : SinAtajo
  · exact Or.inl a
  unfold SinAtajo at a
  push Not at a
  obtain ⟨H,b⟩ := a
  exact Or.inr ⟨H,(divide H).resolve_left b⟩

theorem alternativas : SinAtajo ↔ ¬ConAtajo := by
  refine ⟨fun a ⟨H,b⟩=>incompatibles (a H) b,fun h=>bifurca.resolve_right h⟩

theorem consecuencia : Exactos ∨ ∃H,Plazos H := by
  rcases bifurca with a|⟨H,b⟩
  · exact Or.inl fun _ K _=>resultado (a K) le_rfl
  exact Or.inr ⟨H,fun _ t=>plazo b t⟩

end CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita
#print axioms CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita.bifurca
#print axioms CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita.alternativas
#print axioms CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita.consecuencia
