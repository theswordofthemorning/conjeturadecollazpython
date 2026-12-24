import CodexBAvocetasOchoMilSetecientasSetentaYSieteEntradasParaTodosLosPlazos

/- Codex B · R2054 · Avocetas. Se verifica una condición booleana sobre el estado de cada entrada por el mismo recorrido finito del recuento. -/
namespace CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (intervalo)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto atajo)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa avanza lee visita)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia)
open CodexBAvocetasLaTransicionEnteraDeLasDosVisitas (doble)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz inicio fin previo regresa)
open CodexBAvocetasElFiltroDeLosDosBitsSigueLaParejaReal (pasa)
open CodexBAvocetasElLectorInversoTambienAcotaLasColasDelEncuentro (un_paso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ} {v v₀ v₁ v₂ : Estado}
open CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo (realiza)
open CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves (Sano Paso normal baja franja)
open CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia (ida paso_guia)
open CodexBAvocetasLaDivisionExactaDelLectorDeterminaElBitDelVecino (paso_rival peso_nuevo)
open CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas (Sigue orden separa sigue)
open CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto (Vuelve sano prolonga prueba)
open CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion (Abre borde_izq produce)
open CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector (marcha recorre desde_fin reconstruye)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (ConAtajo)
open CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos (plazo alcanza pregunta)
open CodexBAvocetasOSeReunenASeisOAlgunExcesoSuperaElTecho (Unica)
open CodexBAvocetasElNucleoCierraTodasLasDistanciasHastaSeisImparesDeExceso (seis_cota)
open CodexBAvocetasLaUltimaVezQueElVecinoSuperaUnExcesoFijo (Cola)
open CodexBAvocetasLaUltimaBajadaDeExcesoDeterminaLasDosParidades (Corte existe)
open CodexBAvocetasUnNumeroFinitoDeDesplazamientosAlCruzarElUltimoTecho (inferior superior)
open CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos (corta_seis)
open CodexBAvocetasElDesplazamientoDeUnRivalRealNuncaEsMultiploDeTres (ternario)
open CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas (Acotada libre cubierta)
open CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo (Punto origen_punto en_cruce)
open CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido (Deriva recupera concluye fijo global)
open CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista (acepta termina uno primer)
open CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce (lista suma_hijo padre imprime)
open CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos (consume coincide plazos)
open CodexBAvocetasUnaSumaParaContarLosPuntosSinConstruirLaLista (cuenta largo)
open CodexBAvocetasOchoMilSetecientasSetentaYSieteEntradasParaTodosLosPlazos (tamano pregunta_lista)

def control (f : Estado → Bool) (E : ℕ) : ℕ → Estado → Bool
  | 0,_ => true
  | k+1,v =>
    ((!acepta E v) || f (previo v 1 0)) &&
    ((!pasa (3^E) v 0 0) || control f E k (previo v 0 0)) &&
    ((!pasa (3^E) v 0 1) || control f E k (previo v 0 1)) &&
    ((!pasa (3^E) v 1 0) || control f E k (previo v 1 0)) &&
    ((!pasa (3^E) v 1 1) || control f E k (previo v 1 1))

variable {f : Estado → Bool}

theorem verifica (p : control f E (k+1) v=true) (b : Paso v a t)
    (g : (previo v a t).q≤3^E) : control f E k (previo v a t)=true := by
  have r := uno b g
  obtain ⟨p₁,p₂,_⟩ := b
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;>
    simp only [control,r,Bool.not_true,Bool.false_or,Bool.and_eq_true] at p <;> tauto

theorem resto (p : control f E F raiz=true) (b : Acotada E i v) (a : i≤F) :
    control f E (F-i) v=true := by
  induction b with
  | base => exact p
  | @mas i a t v _ y g ih =>
    have u := ih (by omega)
    rw [show F-i=F-(i+1)+1 by omega] at u
    exact verifica u y g

theorem cada (p : control f E F raiz=true) (b : Punto E F r v) : f v=true := by
  obtain ⟨l,q,u,k,z,rfl,g,y,rfl⟩ := b
  have a := termina.mpr ⟨y,q,u⟩
  have t := resto p g (by omega)
  rw [show F-k=F-(k+1)+1 by omega] at t
  simp only [control,a,Bool.not_true,Bool.false_or,Bool.and_eq_true] at t
  exact t.1.1.1.1

end CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos
#print axioms CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos.verifica
#print axioms CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos.resto
#print axioms CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos.cada
