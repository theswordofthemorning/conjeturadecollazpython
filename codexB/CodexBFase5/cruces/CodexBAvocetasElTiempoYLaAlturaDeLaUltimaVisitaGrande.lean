import CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos

/- Codex B · R2059 · Avocetas. En una primera cita el rival alcanza una visita de la forma indicada después de 107883 pasos o más. Con el censo de distancias hacen falta al menos 52733277 pasos. -/
namespace CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande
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
open CodexBAvocetasElEstadoDeLaListaYLaVisitaEnElMismoCorte (ultimo_punto)
open CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos (alinea_cita encuentro)

def Visita (n d k x B : ℕ) :=
    ∃r q z,10≤r ∧ r≤131 ∧ r<k ∧ B≤k-r ∧ n≤z ∧ (r≤d → z=ultimo d r n) ∧
      3767≤q ∧ q≤80989 ∧ q%2=1 ∧ q%3≠0 ∧
      Ficha 6 131 r (z%2^r) q ∧ iterar (k-r) x=2187*z+q

theorem ventana (h : Ras d n) (b : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃K,k≤K ∧ borde K<n ∧ Extremo (K+1) n) (m : Solo n d k x)
    (f : ¬Plazos H) (o : B+130≤H) : Visita n d k x B := by
  obtain ⟨r,v,z,c,g,y,w,p,t⟩ := encuentro h b e a m f
  have u := coincide.mp p
  obtain ⟨q₁,q₂⟩ := todos u
  obtain ⟨i,j,_,_,_,l⟩ := final_seis t.1
  exact ⟨r,_,z,i,j,g,by omega,y,w,q₁,q₂,l,u.2.2.1,t.1,t.2⟩

theorem interna (h : Ras d n) (b : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃K,k≤K ∧ borde K<n ∧ Extremo (K+1) n) (m : Solo n d k x) :
    Visita n d k x 107883 := ventana h b e a m protegido.1 le_rfl

theorem externa (h : Ras d n) (b : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃K,k≤K ∧ borde K<n ∧ Extremo (K+1) n) (m : Solo n d k x) (p : conjunto) :
    Visita n d k x 52733277 := ventana h b e a m (protegido_externo p).1 le_rfl

end CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande
#print axioms CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande.ventana
#print axioms CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande.interna
#print axioms CodexBAvocetasElTiempoYLaAlturaDeLaUltimaVisitaGrande.externa
