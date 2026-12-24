import CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo

/- Codex B · R1648 · Avocetas. El inverso al empezar un tramo seguido de fechas de peso mínimo ordena simultáneamente los pesos de todos sus prefijos. -/
namespace CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja equivalen)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo finito amplia intervalo)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (precio)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior sin_ciclo distintas)
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (tres altura ajusta)

def Ventana (L n p : ℕ) := ∀i≤L,peso (p+i) n=minimo (p+i)

theorem cero (h : Ventana L n p) : peso p n=minimo p := h 0 (Nat.zero_le _)

theorem unidad (h : peso i n=minimo i) : inversa i n≤1 := by
  rw [inversa,h,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast piso i

theorem orden (u : Ventana L n p) (v : Ventana L n q)
    (l : inversa p n≤ inversa q n) (t : i≤L) :
    peso i (iterar p n)≤peso i (iterar q n) := by
  by_contra! z
  have a := mul_le_mul_of_nonneg_right l (by positivity : (0:ℚ)≤2^i)
  rw [←ajusta,←ajusta] at a
  have k : (3:ℚ)*3^peso i (iterar q n)≤3^peso i (iterar p n) := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) z
  have b := (mul_le_mul_of_nonneg_left k (positiva (p+i) n).le).trans a
  rw [←mul_assoc,mul_comm (inversa (p+i) n) 3] at b
  have g := le_of_mul_le_mul_right b (by positivity)
  exact (tres (u i t)).not_ge (g.trans (unidad (v i t)))

theorem margen (h : Ventana L n p) (t : i≤L) :
    peso i (iterar p n)≤minimo i ∧ minimo i≤peso i (iterar p n)+1 := by
  have u := h i t
  rw [CodexBAvocetasElPrecioDeNoCoincidir.suma] at u
  constructor
  · have a : minimo (p+i)≤minimo p+minimo i := by
      apply Nat.clog_le_of_le_pow
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul (piso p) (piso i)
    rw [cero h] at u
    omega
  apply Nat.clog_le_of_le_pow
  have g := piso (p+i)
  rw [←u,pow_add,pow_add,cero h] at g
  have r := g.trans (Nat.mul_le_mul_right _ (abajo_min p))
  rw [mul_comm 3, mul_assoc] at r
  rw [pow_succ']
  exact Nat.le_of_mul_le_mul_left r (by positivity)

end CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo
#print axioms CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo.cero
#print axioms CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo.unidad
#print axioms CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo.orden
#print axioms CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo.margen
