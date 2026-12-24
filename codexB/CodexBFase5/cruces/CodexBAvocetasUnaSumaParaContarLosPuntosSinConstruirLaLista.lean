import CodexBAvocetasTodosLosElementosDeLaListaSonPuntosValidos

/- Codex B · R2052 · Avocetas. La cuenta suma las ramas aceptadas y sigue cada una de las cuatro transiciones que sobreviven. Se calcula en el núcleo sin tener que imprimir miles de elementos. -/
namespace CodexBAvocetasUnaSumaParaContarLosPuntosSinConstruirLaLista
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

def cuenta (E : ℕ) : ℕ → Estado → ℕ
  | 0,_ => 0
  | k+1,v =>
    (if acepta E v then 1 else 0) +
    (if pasa (3^E) v 0 0 then cuenta E k (previo v 0 0) else 0) +
    (if pasa (3^E) v 0 1 then cuenta E k (previo v 0 1) else 0) +
    (if pasa (3^E) v 1 0 then cuenta E k (previo v 1 0) else 0) +
    (if pasa (3^E) v 1 1 then cuenta E k (previo v 1 1) else 0)

theorem largo (E k i : ℕ) (v : Estado) : (lista E k i v).length=cuenta E k v := by
  induction k generalizing i v with
  | zero => rfl
  | succ k ih =>
    rw [lista,cuenta]
    simp only [List.length_append,apply_ite List.length,List.length_nil,List.length_cons,ih]

end CodexBAvocetasUnaSumaParaContarLosPuntosSinConstruirLaLista
#print axioms CodexBAvocetasUnaSumaParaContarLosPuntosSinConstruirLaLista.largo
