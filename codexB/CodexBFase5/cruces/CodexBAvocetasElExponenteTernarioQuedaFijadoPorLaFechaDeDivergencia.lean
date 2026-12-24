import CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia

/- Codex B · R2062 · Avocetas. El peso al separarse es el mínimo que mantiene la guía. Sólo se puede discrepar en fechas para las que tres veces la potencia mínima excede cuatro veces la potencia binaria. -/
namespace CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes impar)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa positiva)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso)
open CodexBAvocetasUnaFaseIndicaTodasLasParidadesDelPerfil (Franja)
open CodexBAvocetasLaPrimeraLlegadaDejaDosPesosIguales (Paralela)
open CodexBAvocetasLaDistanciaDelPrimerRivalValeCuatroModuloSeis (intervalo)
open CodexBAvocetasBastaMirarDistanciasAcotadasSinElegirUnDestino (Caso)
open CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso (potencia)
open CodexBAvocetasEnUnTramoDePesosIgualesSeGastanLosBitsDeLaDistancia (Rota)
open CodexBAvocetasUnPrefijoDeLargoFijoNecesitaSoloFasesYRestosFinitos (primera)
open CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita (Plazos ConAtajo)
open CodexBAvocetasUnaSolaReunionDeLaGuiaDecideLosPlazosUniformes (exacto atajo)
open CodexBAvocetasLaFaseNormalizadaSeParteEnDos (relativa rango lee)
open CodexBAvocetasDosNaturalesBastanParaCompararLasVisitas (distancia)
open CodexBAvocetasElIntervaloSeActualizaConTresEnteros (Entre)
open CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion (Estado Responde raiz inicio fin previo regresa)
open CodexBAvocetasTodaFaseDeLaFranjaTieneUnOrigenParaCualquierLargo (realiza)
open CodexBAvocetasLosExtremosDelIntervaloQueSeLeeAlReves (Sano Paso normal franja)
open CodexBAvocetasUnaRamaAceptadaRespetaLosPesosYLasVisitas (Sigue)
open CodexBAvocetasLaLecturaInversaTambienCertificaEnSentidoDirecto (Vuelve sano prolonga prueba)
open CodexBAvocetasCadaTramoAlineadoDaUnCaminoDelLector (desde_fin)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u w x y z A B C D E F G H J K L M N P Q R : ℕ}
variable {α β γ : ℚ} {v v₀ v₁ v₂ : Estado}
open CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia (igual distancia_hasta separa)
open CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia (Cambio fase_zona zona)

theorem obliga (l : 4*2^s<3*3^m) (t : 3^m<3*2^s) : m=minimo s ∧ 0<m := by
  have p := piso s
  have a : minimo s≤m := Nat.clog_le_of_le_pow (by omega)
  have b : m≤minimo s := by
    by_contra! y
    have r := Nat.pow_le_pow_right (by decide : 0<3) (show minimo s+1≤m by omega)
    rw [pow_succ] at r
    omega
  have c : 0<m := by
    by_contra! z
    rw [show m=0 by omega,pow_zero] at l
    have : 0<2^s := by positivity
    omega
  omega

theorem coincide (w : Franja α L n) (l : s≤L) (g : Cambio s m α β) :
    peso s n=m ∧ relativa α s n=β := by
  have a := w.2.2 _ l
  obtain ⟨_,_,t,u,e⟩ := g
  rw [inversa] at a
  have v := (div_le_iff₀ (by positivity)).mp a.1
  have f := a.2
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)] at f
  have q : 0<α := by linarith [w.1]
  have d : peso s n=m := by
    rcases lt_trichotomy (peso s n) m with h|h|h
    · have x := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) (show peso s n+1≤m from h)
      rw [pow_succ] at x
      linarith only [mul_le_mul_of_nonneg_left x q.le,e,v,
        mul_lt_mul_of_pos_left u (by positivity : 0<(2:ℚ)^s)]
    · exact h
    have x := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) (show m+1≤peso s n from h)
    rw [pow_succ] at x
    linarith only [mul_le_mul_of_nonneg_left x q.le,f,e,(by positivity : 0≤(2:ℚ)^s),
      mul_le_mul_of_nonneg_left t (by positivity : 0≤(2:ℚ)^s)]
  refine ⟨d,?_⟩
  rw [relativa,inversa,d,div_div_eq_mul_div,div_eq_iff (by positivity)]
  linarith only [e]

end CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia
#print axioms CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia.obliga
#print axioms CodexBAvocetasElExponenteTernarioQuedaFijadoPorLaFechaDeDivergencia.coincide
