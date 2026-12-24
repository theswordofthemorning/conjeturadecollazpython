import CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas

/- Codex B · R2056 · Avocetas. Se transfiere una respuesta negativa sobre plazos a cada estado inicial de la búsqueda inversa, descontando exactamente su largo. -/
namespace CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos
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
open CodexBAvocetasLosLimitesDeLosDesplazamientosDeLasEntradas (rango todos)
open CodexBAvocetasTreintaYDosMillonesDePasosDelRival (conjunto)
open CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes (protegido protegido_externo)
open CodexBAvocetasLosDatosDeUnFinalDeLargoAcotado (cubre)
open CodexBAvocetasCadaFinalDelCatalogoSeDecideEnUnRestoBinario (rival reduce)
open CodexBAvocetasSoloSeNecesitanFasesDeLosPropiosUltimosPasos (comprueba)
open CodexBAvocetasUnaListaFinitaDeFinalesParaTodasLasReunionesOrdenadas (Llega Ficha)
open CodexBAvocetasLaListaComunNoTieneMasDeCientoTreintaYUnPasos (final_seis)
open CodexBAvocetasLosPasosComunesTrasUnaReunionAlineada (mueve siguen)
open CodexBAvocetasAntesDeUnaPrimeraCitaElRivalEntraEnLaListaComun (Solo)
open CodexBAvocetasUnRivalConCualquieraDeLosDosRelojesSePuedeAlinear (Alinea temprana ambos)
open CodexBAvocetasDosAlturasEnLaTrayectoriaDelMismoRival (corte)
open CodexBAvocetasUnaSolaUnidadEnLasDosParidades (ultimo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (Ras)
open CodexBAvocetasLaGuiaLeidaHaciaAtras (Extremo)

theorem tarde (f : ¬Plazos H) (w : Franja α L n) (h : Paralela L n (n+j))
    (a : j%6=4) : H≤L := by
  have v := (intervalo w h).2
  by_contra! q
  exact f ((exacto H).1.mpr ⟨L,j,q,by omega,a,α,n,w,h⟩)

theorem lejos (f : ¬Plazos H) (p : (r,v)∈lista 6 131 0 raiz)
    (b : Vuelve v i v₁) (a : Abre v₁) :
    H≤ i+r ∧ H≤ i+131 := by
  have z := coincide.mp p
  have t : H≤ i+r := by
    by_contra! y
    exact f (concluye (show Deriva 6 131 r i from ⟨v,v₁,z,b,a⟩) y)
  have := z.1
  omega

theorem fechas (p : (r,v)∈lista 6 131 0 raiz) (b : Vuelve v i v₁) (a : Abre v₁) :
    107882≤ i ∧ (conjunto → 52733276≤ i) := by
  have z := (lejos protegido.1 p b a).2
  refine ⟨by omega,fun h=>?_⟩
  have d := (lejos (protegido_externo h).1 p b a).2
  omega

end CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos
#print axioms CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos.tarde
#print axioms CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos.lejos
#print axioms CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos.fechas
