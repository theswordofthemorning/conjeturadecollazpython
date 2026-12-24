import CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente

/- Codex B · R1658 · Avocetas. La lectura por intervalos coincide con las potencias directas en el salto de trescientos mil y certifica los coeficientes a varios millones. -/
namespace CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente division exacto exacto_sup)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (cuota divisor tramo)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (borde_nuevo)
open CodexBAvocetasLaMenorRazonEnteraParaCadaPiso (tope)
open CodexBAvocetasElFactorMinimoPorLaDerecha (techo)
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasUnIntervaloParaUnaRazonDePotenciasEnormes (Encierra paso sube doble)
open CodexBAvocetasLeerLosExponentesBitABit (caja encierra lee)
open CodexBAvocetasCuatroDatosPequenosDecidenElCoeficiente (escala prueba lectura pareja)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem primero : coef 301993=277761 := by
  have c : tope 301993=272872 ∧ techo 301993=277761 :=
    pareja (by decide : 0<125743) (by decide : 0<176251)
      (by decide : 125743*111202=176251*79335+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem segundo : coef 301994=15502073 := by
  have c : tope 301994=15502073 ∧ techo 301994=277761 :=
    pareja (by decide : 0<301994) (by decide : 0<176251)
      (by decide : 301994*111202=176251*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem antiguo : coef 3404483=15502073 := by
  have c : tope 3404483=15502073 ∧ techo 3404483=338394 :=
    pareja (by decide : 0<301994) (by decide : 0<3196191)
      (by decide : 301994*2016572=3196191*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem sigue : coef 3404484=15502073 := by
  have c : tope 3404484=15502073 ∧ techo 3404484=338394 :=
    pareja (by decide : 0<301994) (by decide : 0<3196191)
      (by decide : 301994*2016572=3196191*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem menos : coef 7475800=15502073 := by
  have c : tope 7475800=15502073 ∧ techo 7475800=487322 :=
    pareja (by decide : 0<301994) (by decide : 0<7424107)
      (by decide : 301994*4684090=7424107*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem luego : coef 7475801=15502073 := by
  have c : tope 7475801=15502073 ∧ techo 7475801=487322 :=
    pareja (by decide : 0<301994) (by decide : 0<7424107)
      (by decide : 301994*4684090=7424107*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem palomar : coef 7533846=15502073 := by
  have c : tope 7533846=15502073 ∧ techo 7533846=487322 :=
    pareja (by decide : 0<301994) (by decide : 0<7424107)
      (by decide : 301994*4684090=7424107*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem fin : coef 7533847=15502073 := by
  have c : tope 7533847=15502073 ∧ techo 7533847=487322 :=
    pareja (by decide : 0<301994) (by decide : 0<7424107)
      (by decide : 301994*4684090=7424107*190537+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

end CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.primero
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.segundo
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.antiguo
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.sigue
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.menos
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.luego
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.palomar
#print axioms CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.fin
