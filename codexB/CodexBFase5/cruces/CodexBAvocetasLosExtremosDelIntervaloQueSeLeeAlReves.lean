import CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo

/- Codex B · R2038 · Avocetas. Se lee desde la reunión sin cota sobre la potencia. Cada paso conserva un intervalo racional no vacío con extremo izquierdo incluido. -/
namespace CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves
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

def Sano (v : Estado) :=
  0<v.p ∧ v.p≤v.l ∧ v.l<v.u ∧ v.u≤3*v.p ∧ 0<v.q

def Paso (v : Estado) (a t : ℕ) := a≤1 ∧ t≤1 ∧ ∃Q,pasa Q v a t=true

theorem normal (h : Paso v a t) :
    let z := previo v a t
    z.l<z.u ∧ 0<z.q ∧ 0<z.d ∧ v.q*3^a=z.q*3^t ∧
      2*v.d+v.q*a=3^t*z.d+t := by
  obtain ⟨Q,b⟩ := h.2.2
  simp only [pasa,decide_eq_true_eq] at b
  exact ⟨b.1,b.2.1,b.2.2.2⟩

theorem baja (h : Sano v) (e : Paso v a t) : Sano (previo v a t) := by
  have g := normal e
  exact ⟨Nat.mul_pos h.1 (by positivity),le_max_right ..,g.1,min_le_right ..,g.2.1⟩

theorem franja (h : Sano v) (e : Entre v.p v.l v.u β) : 1≤β ∧ β<3 := by
  obtain ⟨p,q,_,t,_⟩ := h
  have a : 0<(v.p:ℚ) := by exact_mod_cast p
  have b : (v.p:ℚ)≤v.l := by exact_mod_cast q
  have d : (v.u:ℚ)≤3*v.p := by exact_mod_cast t
  constructor
  · apply le_of_mul_le_mul_left _ a
    linarith only [b,e.1]
  apply lt_of_mul_lt_mul_left _ a.le
  linarith only [e.2,d]

end CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves
#print axioms CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves.normal
#print axioms CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves.baja
#print axioms CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves.franja
