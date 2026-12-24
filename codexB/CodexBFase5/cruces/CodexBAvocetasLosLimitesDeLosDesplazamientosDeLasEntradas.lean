import CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos

/- Codex B · R2055 · Avocetas. Cada desplazamiento de la lista común está entre 3767 y 80989. La comprobación usa el árbol acotado del lector inverso. -/
namespace CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas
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
open CodexBAvocetasComprobarUnaCondicionEnTodosLosPuntosSinImprimirlos (control verifica cada)

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def rango (v : Estado) : Bool := decide (3767≤v.d ∧ v.d≤80989)

theorem acotados : control rango 6 131 raiz=true := by decide +kernel

theorem todos (b : Punto 6 131 r v) : 3767≤v.d ∧ v.d≤80989 := by
  exact of_decide_eq_true (cada acotados b)

end CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas
#print axioms CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas.acotados
#print axioms CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas.todos
