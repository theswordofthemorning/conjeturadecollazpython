import CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro

/- Codex B · R1659 · Avocetas. Se calculan las últimas alturas cubiertas y las siguientes con la cota de tercios, el coste por bloques y el descuento que impide las repeticiones. -/
namespace CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits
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
open CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro (primero segundo antiguo sigue menos luego palomar fin)

theorem inicial : borde 3404483=17592181331086 ∧ borde 3404484=17592186498444 := by
  rw [borde,borde,antiguo,sigue]
  decide

theorem medio : reducido 7475800=17592185568319 ∧ reducido 7475801=17592187921534 := by
  rw [reducido,reducido,menos,luego]
  decide

theorem tamano : reducido 7533846=17728780267716 ∧
    3*reducido 7533846+7533846+1≤2^46 := by
  rw [reducido,palomar]
  decide +kernel

theorem nuevo :
    borde_nuevo 7533846 46=17592185229159 ∧ borde_nuevo 7533847 46=17592187564243 := by
  rw [borde_nuevo,borde_nuevo,palomar,fin]
  decide +kernel

end CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits
#print axioms CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits.inicial
#print axioms CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits.medio
#print axioms CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits.tamano
#print axioms CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits.nuevo
