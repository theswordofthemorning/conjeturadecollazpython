import CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado

/- Codex B · R1678 · Avocetas. Con ventanas de 46 pasos y cobro de 11 fichas, el tramo de 44 bits basta para un lado superior a ocho millones. -/
namespace CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones
open CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente (pareja)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasCuantasPalabrasPuedenGastarComoMaximoK (opciones)
open CodexBAvocetasLasVentanasQueEmpiezanEnUnEmpateDePeso (ancho)
open CodexBAvocetasContarLasVentanasParaCadaPagoPosible (reserva)
open CodexBAvocetasLaTasaQueDejaElRecuentoDeLasExcepciones (divisor cuota)
open CodexBAvocetasElSaltoPorInduccionEnElLadoDelCuadrado (borde sube)
open Finset
variable {d k n s D : ℕ}

theorem antes : coef 8006262=15502073 := by
  have c : tope 8006262=15502073 ∧ techo 8006262=503138 :=
    pareja (by decide : 0<301994) (by decide : 0<7726101)
      (by decide : 301994*4874627=7726101*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem despues : coef 8006263=15502073 := by
  have c : tope 8006263=15502073 ∧ techo 8006263=503138 :=
    pareja (by decide : 0<301994) (by decide : 0<7726101)
      (by decide : 301994*4874627=7726101*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem carga : ancho 46=17 ∧ opciones 17 10=69650 ∧ reserva 46 11=5450496 := by
  decide +kernel

theorem bordes :
    borde 8006262 46 11=17592184072831 ∧ borde 8006263 46 11=17592186259845 := by
  rw [borde,borde,antes,despues,cuota,cuota,CodexBAvocetasCuantoPuedenPagarEnTotalLasVentanasQueSeSolapan.techo,carga.2.2]
  decide +kernel

theorem tamano : reducido 8006262=18840476534644 ∧ 3*reducido 8006262+8006262+1≤2^46 := by
  rw [reducido,antes]
  decide +kernel

end CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones
#print axioms CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones.antes
#print axioms CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones.despues
#print axioms CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones.carga
#print axioms CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones.bordes
#print axioms CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones.tamano
