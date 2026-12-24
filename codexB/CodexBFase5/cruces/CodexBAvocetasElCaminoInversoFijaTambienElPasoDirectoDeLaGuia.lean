import CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves

/- Codex B · R2039 · Avocetas. Cualquier fase del intervalo de la rama lee exactamente el bit elegido por el recorrido inverso y su imagen regresa al intervalo del padre. -/
namespace CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia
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

theorem ida (e : Entre (previo v a t).p (previo v a t).l (previo v a t).u γ) :
    Entre v.p v.l v.u (3^a*γ/2) := by
  simp only [Entre,previo] at e
  push_cast at e
  obtain ⟨e₁,e₂⟩ := e
  have g := (max_le_iff.mp e₁).1
  have u := (lt_min_iff.mp e₂).1
  constructor <;> linarith only [g,u]

theorem paso_guia (h : Sano v) (p : Paso v a t) (w : Franja α L n) (k : i<L)
    (e : Entre (previo v a t).p (previo v a t).l (previo v a t).u (relativa α i n)) :
    iterar i n%2=a ∧ Entre v.p v.l v.u (relativa α (i+1) n) := by
  have q := ida e
  have g := franja h q
  have r : iterar i n%2=a := by
    have y := lee w k
    rcases (show a=0 ∨ a=1 by have := p.1;omega) with rfl|rfl
    · have f : ¬relativa α i n<2 := by rw [pow_zero] at g;linarith only [g.1]
      have := mt y.mp f
      omega
    exact y.mpr (by rw [pow_one] at g;linarith only [g.2])
  have d := avanza α i n
  rw [r] at d
  rw [show relativa α (i+1) n=3^a*relativa α i n/2 by linarith only [d]]
  exact ⟨r,q⟩

end CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia
#print axioms CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia.ida
#print axioms CodexBAvocetasElCaminoInversoFijaTambienElPasoDirectoDeLaGuia.paso_guia
