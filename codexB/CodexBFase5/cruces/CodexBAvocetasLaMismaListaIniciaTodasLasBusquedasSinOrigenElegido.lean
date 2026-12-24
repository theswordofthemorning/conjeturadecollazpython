import CodexBAvocetasLosPuntosDePartidaParaSeguirRetrocediendo

/- Codex B · R2048 · Avocetas. Los plazos se deciden continuando la lectura desde una lista de estados de los últimos pasos. Para preguntar si hay algún plazo basta dejar libre la duración de esa continuación. -/
namespace CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido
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

def Deriva (E F r i : ℕ) :=
  ∃v u,Punto E F r v ∧ Vuelve v i u ∧ Abre u

theorem recupera (c : Unica E) (f : Cola E F) (a : Plazos H) :
    ∃r i,0< i ∧ i+r<H ∧ Deriva E F r i := by
  obtain ⟨L,j,v,_,t,α,n,w,h⟩ := (exacto H).1.mp a
  obtain ⟨K,l,y,p,b⟩ := primera w h
  obtain ⟨i,z⟩ := existe c f y p b (by omega) (by omega)
  obtain ⟨u,g,e⟩ := en_cruce y p b z
  have k := z.2.1
  obtain ⟨s,m,q⟩ := recorre (v:=u) y p b (show 0+i≤K by omega) (by rwa [Nat.zero_add])
  obtain ⟨q₁,q₂,q₃⟩ := inicio y q
  exact ⟨K-i,i,z.1,by omega,u,s,g,m,q₁,q₂.symm ▸ t,q₃⟩

theorem concluye (a : Deriva E F r i) (l : i+r<H) : Plazos H := by
  obtain ⟨v,u,p,w,t⟩ := a
  exact plazo (prolonga (origen_punto p) w) t (by omega)

theorem fijo (H : ℕ) : Plazos H ↔ ∃r i,0< i ∧ i+r<H ∧ Deriva 6 131 r i :=
  ⟨recupera seis_cota corta_seis,by rintro ⟨r,i,_,g,d⟩;exact concluye d g⟩

theorem global : ConAtajo ↔ ∃r i,Deriva 6 131 r i := by
  rw [atajo]
  constructor
  · rintro ⟨H,t⟩
    obtain ⟨r,i,_,_,d⟩ := (fijo H).mp t
    exact ⟨r,i,d⟩
  rintro ⟨r,i,d⟩
  exact ⟨i+r+1,concluye d (by omega)⟩

end CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido
#print axioms CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido.recupera
#print axioms CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido.concluye
#print axioms CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido.fijo
#print axioms CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido.global
