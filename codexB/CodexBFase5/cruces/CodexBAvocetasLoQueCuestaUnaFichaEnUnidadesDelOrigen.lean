import CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK

/- Codex B · R1668 · Avocetas. Cada exceso cuesta más de dos novenos en la diferencia de inversos y más de cuatro si la guía se detuvo. -/
namespace CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto decide_pesos)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (Admite gasto total avanza quietas abren activas cierran rango saldo paso aperturas activacion cierre pausas)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (anterior cargo balance contiene coste_min tope)
open CodexBAvocetasComoIndicarLosCierresInclusoSiQuedaSaldo (citas codigo crece estricta rango_inyectivo dentro cantidad lee)
open CodexBAvocetasDosConjuntosDeIgualTamanoIdentificanElResto (huella recupera reconstruye)
open CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK (opciones pares permite cota cuenta)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa final_cualquiera)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia)
open CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes (positiva_dif desglose)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (tres altura)

theorem admite (h : Ras d x) (v : Previa (d+1) y) : Admite d x y :=
  fun i t=>(h i t).trans_le (limite v (by omega))

theorem menor (i x y : ℕ) : gasto i x y≤2 := by
  unfold gasto
  split_ifs <;> decide

theorem tercio (u : peso i x<peso i y) : 3*inversa i y≤ inversa i x := by
  have a : (3:ℚ)*3^peso i x≤3^peso i y := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) u
  rw [inversa,inversa,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm 3 (2^i:ℚ),mul_assoc]
  exact mul_le_mul_of_nonneg_left a (by positivity)

theorem cobra (h : Ras d x) (l : i<d) (u : peso (i+1) x<peso (i+1) y) :
    2*(gasto i x y:ℚ)<9*diferencia (i+1) x y := by
  have z := tercio u
  unfold gasto diferencia
  rw [ite_eq_left u]
  split
  · norm_num
    linarith only [z,tres (h (i+1) l)]
  next t =>
    have g : iterar i x%2=0 := by
      unfold avanza at t
      have e := partes i x
      omega
    have r := (CodexBAvocetasElCosteDeLasCuatroTerminaciones.par g).2
    norm_num
    linarith only [z,r,tres (h i l.le)]

theorem vale (h : Ras d x) (v : Previa (d+1) y) (l : i<d) :
    2*(gasto i x y:ℚ)≤9*diferencia (i+1) x y := by
  by_cases u : peso (i+1) x<peso (i+1) y
  · exact (cobra h l u).le
  rw [gasto,ite_eq_right u,Nat.cast_zero,mul_zero]
  exact mul_nonneg (by norm_num) (positiva_dif h v l)

end CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen
#print axioms CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen.admite
#print axioms CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen.menor
#print axioms CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen.tercio
#print axioms CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen.cobra
#print axioms CodexBAvocetasLoQueCuestaUnaFichaEnUnidadesDelOrigen.vale
