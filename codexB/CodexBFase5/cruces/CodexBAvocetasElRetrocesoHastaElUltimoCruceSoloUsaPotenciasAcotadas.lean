import CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos

/- Codex B · R2046 · Avocetas. El lector puede retroceder con límite de potencia hasta el instante siguiente al último cruce y desde allí dar el paso impar frente al par. -/
namespace CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas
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

inductive Acotada (E : ℕ) : ℕ → Estado → Prop
  | base : Acotada E 0 raiz
  | mas {k a t : ℕ} {v : Estado} (c : Acotada E k v) (p : Paso v a t)
      (q : (previo v a t).q≤3^E) : Acotada E (k+1) (previo v a t)

theorem libre (c : Acotada E k v) : Vuelve raiz k v := by
  induction c with
  | base => exact Vuelve.cero
  | mas _ p _ ih => exact Vuelve.agrega ih p

theorem cubierta (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (k : i+r=L) (a : ∀s,i≤s → s≤L → peso s (n+j)≤peso s n+E) :
    ∃v,Acotada E r v ∧ Responde v α i n j := by
  induction r generalizing i with
  | zero =>
    rw [Nat.add_zero] at k
    exact ⟨raiz,Acotada.base,k.symm ▸ fin w h⟩
  | succ r ih =>
    obtain ⟨v,g,z⟩ := ih (i:=i+1) (by omega) (fun s l u=>a _ (by omega) u)
    have p := marcha w h b (by omega) z
    have e := regresa w h (by omega) z
    refine ⟨_,Acotada.mas g p ?_,e⟩
    rw [e.2.2.1,potencia]
    have := a i le_rfl (by omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)

end CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas
#print axioms CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas.libre
#print axioms CodexBAvocetasElRetrocesoHastaElUltimoCruceSoloUsaPotenciasAcotadas.cubierta
