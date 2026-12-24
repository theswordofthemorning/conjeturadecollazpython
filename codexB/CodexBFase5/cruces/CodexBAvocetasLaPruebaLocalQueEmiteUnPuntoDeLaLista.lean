import CodexBAvocetasLaMismaListaIniciaTodasLasBusquedasSinOrigenElegido

/- Codex B · R2049 · Avocetas. En la última bajada sólo se antepone el bit impar frente al par. Los otros pares de bits quedan para el retroceso dentro del techo. -/
namespace CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista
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

def acepta (E : ℕ) (v : Estado) : Bool :=
  pasa (3^(E+1)) v 1 0 && decide ((previo v 1 0).q=3^(E+1) ∧ (previo v 1 0).d%3≠0)

theorem termina :
    acepta E v=true ↔ Paso v 1 0 ∧ (previo v 1 0).q=3^(E+1) ∧ (previo v 1 0).d%3≠0 := by
  rw [acepta,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,t⟩
    exact ⟨⟨by decide,by decide,_,p⟩,t⟩
  rintro ⟨p,g,h⟩
  obtain ⟨l,q,d,c,t⟩ := normal p
  exact ⟨decide_eq_true ⟨l,q,g.le,d,c,t⟩,g,h⟩

theorem uno (h : Paso v a t) (l : (previo v a t).q≤3^E) :
    pasa (3^E) v a t=true := by
  obtain ⟨u,q,d,c,b⟩ := normal h
  exact decide_eq_true ⟨u,q,l,d,c,b⟩

theorem primer (p : pasa (3^E) v a t=true) (g : a≤1) (h : t≤1) :
    Paso v a t ∧ (previo v a t).q≤3^E := by
  refine ⟨⟨g,h,_,p⟩,?_⟩
  simp only [pasa,decide_eq_true_eq] at p
  exact p.2.2.1

end CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista
#print axioms CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista.termina
#print axioms CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista.uno
#print axioms CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista.primer
