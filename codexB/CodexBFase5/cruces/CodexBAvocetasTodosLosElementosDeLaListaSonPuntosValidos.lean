import CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce

/- Codex B · R2051 · Avocetas. La prueba finita del estado al salir del techo acepta exactamente los puntos que aparecen en la lista, sin ninguna condición sobre el tiempo anterior al cruce. -/
namespace CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos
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

theorem consume (b : Acotada E i v) (l : i+k=F) (t : (r,v₁)∈lista E k i v) :
    Punto E F r v₁ := by
  induction k generalizing i v with
  | zero => simp [lista] at t
  | succ k ih =>
    have paso (a t : ℕ) (q : a≤1) (y : t≤1)
        (h : (r,v₁)∈(if pasa (3^E) v a t then lista E k (i+1) (previo v a t) else [])) :
        Punto E F r v₁ := by
      split at h
      · rename_i p
        obtain ⟨z,u⟩ := primer p q y
        exact ih (Acotada.mas b z u) (by omega) h
      simp at h
    rw [lista] at t
    simp only [List.mem_append] at t
    rcases t with (((g|g)|g)|g)|g
    · split at g
      · rename_i f
        obtain ⟨p,q,u⟩ := termina.mp f
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp g)
        exact ⟨by omega,q,u,i,v,rfl,b,p,rfl⟩
      simp at g
    · exact paso 0 0 (by decide) (by decide) g
    · exact paso 0 1 (by decide) (by decide) g
    · exact paso 1 0 (by decide) (by decide) g
    exact paso 1 1 (by decide) (by decide) g

theorem coincide : (r,v)∈lista E F 0 raiz ↔ Punto E F r v :=
  ⟨consume Acotada.base (Nat.zero_add _),imprime⟩

theorem plazos (H : ℕ) :
    Plazos H ↔ ∃r i,0< i ∧ i+r<H ∧
      ∃v u,(r,v)∈lista 6 131 0 raiz ∧ Vuelve v i u ∧ Abre u := by
  simp only [fijo,Deriva,coincide]

end CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos
#print axioms CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos.consume
#print axioms CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos.coincide
#print axioms CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos.plazos
