import CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos

/- Codex B · R2057 · Avocetas. En la última caída del exceso el desplazamiento de la ficha es exactamente el del estado guardado. También se conserva su límite inferior en la reunión efectiva. -/
namespace CodexBAvocetasElEstadoDeLaListaYLaVisitaEnElMismoCorte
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
open CodexBAvocetasLaDuracionPendienteDesdeCualquieraDeLosPuntos (tarde lejos fechas)

theorem ultimo_punto (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (t : j%6=4) :
    ∃i v,0< i ∧ i<L ∧ (L-i,v)∈lista 6 131 0 raiz ∧
    Llega 6 131 (L-i) v.d (iterar i n) (iterar i (n+j)) := by
  obtain ⟨i,g⟩ := existe seis_cota corta_seis w h b (by omega) (by omega)
  obtain ⟨v,p,e⟩ := en_cruce w h b g
  obtain ⟨D,m,u,y⟩ := cubre w h b g
  obtain ⟨l,r,_,q,o,_⟩ := g
  have a := CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas.descompone h r.le
  rw [←e.2.2.1,←e.2.2.2,p.2.1] at a
  have z : v.d=D := by omega
  rw [u] at y
  refine ⟨i,v,l,r,imprime p,?_⟩
  rw [z]
  exact ⟨⟨m,Nat.mod_lt _ (by positivity),comprueba w r o,(reduce m.1).mp y⟩,u⟩

end CodexBAvocetasElEstadoDeLaListaYLaVisitaEnElMismoCorte
#print axioms CodexBAvocetasElEstadoDeLaListaYLaVisitaEnElMismoCorte.ultimo_punto
