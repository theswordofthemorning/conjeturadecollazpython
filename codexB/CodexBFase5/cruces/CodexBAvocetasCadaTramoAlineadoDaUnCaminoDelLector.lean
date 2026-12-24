import CodexBAvocetasUnaDistanciaAdmisibleAlFinalDelRetrocesoProduceUnaPrimeraReunion

/- Codex B · R2044 · Avocetas. A partir de cualquier posición se recuperan todas las anteriores hasta el punto indicado. La llegada al estado de apertura reproduce la distancia original. -/
namespace CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector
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

theorem marcha (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (l : i<L) (e : Responde v α (i+1) n j) :
    Paso v (iterar i n%2) (iterar i (n+j)%2) := by
  refine ⟨by omega,by omega,3^peso i (n+j),?_⟩
  exact un_paso w h b l e (Nat.le_add_left ..)

theorem recorre (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (l : i+k≤L) (e : Responde v α (i+k) n j) :
    ∃u,Vuelve v k u ∧ Responde u α i n j := by
  induction k generalizing v with
  | zero => exact ⟨v,Vuelve.cero,e⟩
  | succ k ih =>
    rw [←Nat.add_assoc] at e
    have p := marcha w h b (show i+k<L by omega) e
    obtain ⟨u,g,t⟩ := ih (by omega) (regresa w h (by omega) e)
    exact ⟨u,by rw [Nat.add_comm k 1];exact prolonga (Vuelve.agrega Vuelve.cero p) g,t⟩

theorem desde_fin (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (l : i≤L) : ∃v,Vuelve raiz (L-i) v ∧ Responde v α i n j := by
  exact recorre w h b (by omega) (by rw [Nat.add_sub_of_le l];exact fin w h)

theorem reconstruye (w : Franja α L n) (h : Paralela L n (n+j)) (b : Rota L n (n+j))
    (t : j%6=4) : ∃v,Vuelve raiz L v ∧ Abre v ∧ v.d=j := by
  obtain ⟨v,g,p⟩ := desde_fin w h b (Nat.zero_le _)
  obtain ⟨r,d,f⟩ := inicio w p
  exact ⟨v,g,⟨r,d.symm ▸ t,f⟩,d⟩

end CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector
#print axioms CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector.marcha
#print axioms CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector.recorre
#print axioms CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector.desde_fin
#print axioms CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector.reconstruye
