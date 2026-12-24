import CodexBAvocetasElPrimerBitDistintoSeLeeEnLaDistancia

/- Codex B · R2061 · Avocetas. Al separarse la guía hace un paso par y su fase normalizada vale al menos dos. Eso obliga al multiplicador de la parte impar a estar en un intervalo corto de potencias de tres. -/
namespace CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia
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

def Cambio (s m : ℕ) (α β : ℚ) :=
  1≤α ∧ α<3/2 ∧ 2≤β ∧ β<3 ∧ (2:ℚ)^s*β=3^m*α

theorem fase_zona (w : Franja α L n) (l : s<L) (g : iterar s n%2=0) :
    Cambio s (peso s n) α (relativa α s n) := by
  have b := lee w l
  have t := rango w l.le
  refine ⟨w.1,w.2.1,le_of_not_gt (mt b.mpr (by omega)),t.2,?_⟩
  rw [relativa,inversa]
  field_simp

theorem zona (h : Cambio s m α β) : 4*2^s<3*3^m ∧ 3^m<3*2^s := by
  obtain ⟨a,b,c,d,e⟩ := h
  have p : 0<(2:ℚ)^s := by positivity
  have q : 0<(3:ℚ)^m := by positivity
  have l : 4*(2:ℚ)^s<3*3^m := by
    linarith only [e,mul_le_mul_of_nonneg_left c p.le,mul_lt_mul_of_pos_left b q]
  have r : (3:ℚ)^m<3*2^s := by
    linarith only [e,mul_le_mul_of_nonneg_left a q.le,mul_lt_mul_of_pos_left d p]
  exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩

end CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia
#print axioms CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia.fase_zona
#print axioms CodexBAvocetasLaFaseYElPesoDeLaPrimeraDivergencia.zona
