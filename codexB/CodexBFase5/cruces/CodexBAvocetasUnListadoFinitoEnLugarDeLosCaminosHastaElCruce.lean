import CodexBAvocetasLaPruebaLocalQueEmiteUnPuntoDeLaLista

/- Codex B · R2050 · Avocetas. Cada punto emitido en el último cruce aparece en una lista que se calcula con cuatro decisiones por visita. El parámetro de recursión es el número de pasos aún disponibles. -/
namespace CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce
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

def lista (E : ℕ) : ℕ → ℕ → Estado → List (ℕ × Estado)
  | 0,_,_ => []
  | k+1,i,v =>
    (if acepta E v then [(i+1,previo v 1 0)] else []) ++
    (if pasa (3^E) v 0 0 then lista E k (i+1) (previo v 0 0) else []) ++
    (if pasa (3^E) v 0 1 then lista E k (i+1) (previo v 0 1) else []) ++
    (if pasa (3^E) v 1 0 then lista E k (i+1) (previo v 1 0) else []) ++
    (if pasa (3^E) v 1 1 then lista E k (i+1) (previo v 1 1) else [])

theorem suma_hijo (p : Paso v a t) (g : (previo v a t).q≤3^E)
    (h : (r,v₁)∈lista E k (i+1) (previo v a t)) : (r,v₁)∈lista E (k+1) i v := by
  have x := uno p g
  obtain ⟨p₁,p₂,_⟩ := p
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;>
    simp only [lista,List.mem_append,x,ite_true] <;> tauto

theorem padre (b : Acotada E i v) (p : i≤F) (h : (r,v₁)∈lista E (F-i) i v) :
    (r,v₁)∈lista E F 0 raiz := by
  induction b with
  | base => exact h
  | @mas i a t v _ y g ih =>
    apply ih (by omega)
    rw [show F-i=F-(i+1)+1 by omega]
    exact suma_hijo y g h

theorem imprime (h : Punto E F r v) : (r,v)∈lista E F 0 raiz := by
  obtain ⟨l,q,u,k,z,rfl,g,p,rfl⟩ := h
  have t := termina.mpr ⟨p,q,u⟩
  apply padre g (by omega)
  rw [show F-k=F-(k+1)+1 by omega,lista]
  simp only [List.mem_append,t,ite_true,List.mem_singleton]
  tauto

end CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce
#print axioms CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce.suma_hijo
#print axioms CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce.padre
#print axioms CodexBAvocetasUnListadoFinitoEnLugarDeLosCaminosHastaElCruce.imprime
