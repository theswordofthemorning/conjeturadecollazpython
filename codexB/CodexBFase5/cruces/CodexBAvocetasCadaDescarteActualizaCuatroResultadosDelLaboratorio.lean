import CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes

/- Codex B · R2007 · Avocetas. De la misma prueba se deducen ausencia de plazos uniformes, protección de las guías, excepciones máximas en cada largo y período común mínimo. -/
namespace CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja escala limites)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (diferencia)
open CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil (encadena)
open CodexBAvocetasSinAcotarElLargoDeLaGuia (Descartadas)
open CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado (Escapa)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso Ras)
open CodexBAvocetasLaFaseDeUnPrefijoYLosFactoresDeSusPasos (fase factor rango)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (inferior bajo resta)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (monotono)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H J K L M N P Q R S : ℕ}
variable {α β γ : ℚ}
open CodexBAvocetasElMayorInversoSePuedePonerAlPrincipioDelBloque (Malla despues antes enlaza)
open CodexBAvocetasCadaPosicionSeCargaAUnTerminoDistintoDeLaGuia (total mueve gira suma_una)
open CodexBAvocetasLaSumaDeLasInversasPorBloquesCompletosOParciales (positiva_total acotada varias agrupada)
open CodexBAvocetasLasFasesDeTodoUnBloqueConDosEnteros (datos correcto potencias calcula valida)
open CodexBAvocetasUnCertificadoEnteroParaAcotarElRelojPorBloques (bloque corte descarta)
open CodexBAvocetasCuatrocientosOchentaYCincoTerminosParaLosDosHorizontes (cuatrocientos certificado censo)
open CodexBAvocetasUnSoloRestoYUnaSolaPreguntaPorHorizonte (Dura)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (en_el_reloj)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto)
open CodexBAvocetasLaExcepcionSePuedeElegirConPerdidaCero (maximo)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (En)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro Cita)
open CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes (periodo)
open CodexBAvocetasElPeriodoComunDeTodosLosRectangulosMenores (Comun)

def Proteccion (H : ℕ) := (¬Plazos H) ∧
  (∀{d n k : ℕ},Ras d n → k≤d → k≤H → ¬Cita n d k) ∧
  (∀d B,∃n,B<n ∧ Extrema d n ∧ En d 0 n ∧ ¬Dentro n d H) ∧
  (∀D K p,K≤H → (Comun D K p ↔ periodo D K∣p))

theorem lleva (h : ¬Escapa H) : Proteccion H := by
  have b : Dura H := fun _ e v=>h (en_el_reloj e v)
  refine ⟨fun p=>h ((exacto H).1.mp p),?_,maximo h,
    fun D K p l=>CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.resultado b l⟩
  intro d n k a u v r
  exact h (CodexBAvocetasUnaPruebaFinitaParaTodosLosLargosConRelojRivalAcotado.limite ⟨d,n,k,a,u,v,r⟩)

end CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio
#print axioms CodexBAvocetasCadaDescarteActualizaCuatroResultadosDelLaboratorio.lleva
