import CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector

/- Codex B · R2045 · Avocetas. Un solo recorrido inverso de menos pasos que el plazo, con el extremo inicial admitido y la distancia cuatro módulo seis, decide la misma pregunta que las dos trayectorias. -/
namespace CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos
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

theorem plazo (b : Vuelve raiz L v) (a : Abre v) (l : L<H) : Plazos H := by
  obtain ⟨α,n,_,w,h,_⟩ := produce b a
  have z := (intervalo w h).2
  exact (exacto H).1.mpr ⟨L,v.d,l,by omega,a.2.1,α,n,w,h⟩

theorem alcanza (H : ℕ) : Plazos H ↔ ∃L<H,∃v,Vuelve raiz L v ∧ Abre v := by
  constructor
  · intro y
    obtain ⟨L,j,l,_,p,α,n,w,h⟩ := (exacto H).1.mp y
    obtain ⟨k,g,t,r,b⟩ := primera w h
    obtain ⟨v,u,d,_⟩ := reconstruye t r b p
    exact ⟨k,by omega,v,u,d⟩
  rintro ⟨L,l,v,b,a⟩
  exact plazo b a l

theorem pregunta : ConAtajo ↔ ∃L v,Vuelve raiz L v ∧ Abre v := by
  rw [atajo]
  constructor
  · rintro ⟨H,t⟩
    obtain ⟨L,_,v,a⟩ := (alcanza H).mp t
    exact ⟨L,v,a⟩
  rintro ⟨L,v,b,a⟩
  exact ⟨L+1,plazo b a (by omega)⟩

end CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos
#print axioms CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos.plazo
#print axioms CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos.alcanza
#print axioms CodexBAvocetasUnCaminoDesdeLaRaizEquivaleALosPlazos.pregunta
