import CodexBAvocetasElEstadoDeLaListaYLaVisitaEnElMismoCorte

/- Codex B · R2058 · Avocetas. En una primera cita el tiempo hasta el último cruce en la propia órbita rival es estrictamente mayor que el horizonte protegido menos el largo del final. -/
namespace CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos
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

theorem alinea_cita (a : Alinea n d k x D y) (v : x<n) (m : Solo n d k x) (f : ¬Plazos H) :
    ∃r v,H<k ∧ r<k ∧ (r,v)∈lista 6 131 0 raiz ∧
      Llega 6 131 r v.d (ultimo D r y) (ultimo k r x) := by
  obtain ⟨L,j,l,t,_,u,⟨α,w⟩,g⟩ := corte a v
  rw [u] at g
  obtain ⟨M,b,w₁,h₁,b₁⟩ := primera w g
  have z := tarde f w₁ h₁ t
  obtain ⟨i,s,_,e,c,q⟩ := ultimo_punto w₁ h₁ b₁ t
  have p : L-M+(M-i)=L-i := by omega
  have d₁ := a.1
  rw [←u,mueve l.le (by omega),mueve (show L≤D by omega) (by omega),←p] at q
  have h := siguen (p:=L-M) a (by omega) q
  have hd := m.1
  have r : L-M=0 := by
    by_contra! y
    exact m.2 (h 1 (by omega))
  rw [r,zero_add] at q
  exact ⟨M-i,s,by omega,by omega,c,q⟩

theorem encuentro (h : Ras d n) (b : x<n) (e : iterar k x=iterar d n)
    (a : k≤d ∨ ∃K,k≤K ∧ borde K<n ∧ Extremo (K+1) n) (m : Solo n d k x)
    (f : ¬Plazos H) :
    ∃r v z,H<k ∧ r<k ∧ n≤z ∧ (r≤d → z=ultimo d r n) ∧
      (r,v)∈lista 6 131 0 raiz ∧ Llega 6 131 r v.d z (ultimo k r x) := by
  have z : ∃D y,Alinea n d k x D y := by
    rcases a with t|⟨K,t,l,o⟩
    · exact ⟨d,n,temprana h t e b⟩
    exact ambos h e b t l o
  obtain ⟨D,y,u⟩ := z
  obtain ⟨r,v,c,g,q,p⟩ := alinea_cita u b m f
  exact ⟨r,v,_,c,g,u.2.2.2.2.1 r g.le,fun t=>u.2.2.2.2.2 r (by omega),q,p⟩

end CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos
#print axioms CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos.alinea_cita
#print axioms CodexBAvocetasLaCitaEntraEnLaListaDespuesDeLosDosHorizontesReducidos.encuentro
