import CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes

/- Codex B · R1661 · Avocetas. La comprobación de intervalos se aplica a los dos lados del salto de diez mil millones. Los exponentes superan la capacidad de una evaluación directa ordinaria. -/
namespace CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos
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
open CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits (inicial medio tamano nuevo)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja equivalen)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo intervalo amplia)
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36 todos largos)
open CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva (traslada copias extremos)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (salto)
open CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos (sube)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo)
open Salidas (iterar)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem previo : coef 8890853027=9447912336 := by
  have c : tope 8890853027=9447912336 ∧ techo 8890853027=3253012762 :=
    pareja (by decide : 0<630138897) (by decide : 0<8549443900)
      (by decide : 630138897*5394098533=8549443900*397573379+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem siguiente : coef 8890853028=9447912336 := by
  have c : tope 8890853028=9447912336 ∧ techo 8890853028=3253012762 :=
    pareja (by decide : 0<630138897) (by decide : 0<8549443900)
      (by decide : 630138897*5394098533=8549443900*397573379+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem antes : coef 10439860590=10447097854 := by
  have c : tope 10439860590=9447912336 ∧ techo 10439860590=10447097854 :=
    pareja (by decide : 0<630138897) (by decide : 0<9809721694)
      (by decide : 630138897*6189245291=9809721694*397573379+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide

theorem despues : coef 10439860591=98783722252 := by
  have c : tope 10439860591=98783722252 ∧ techo 10439860591=10447097854 :=
    pareja (by decide : 0<10439860591) (by decide : 0<9809721694)
      (by decide : 10439860591*6189245291=9809721694*6586818670+1) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
  rw [coef,c.1,c.2]
  decide


theorem tercios :
    borde 8890853027=27999999997118747024 ∧ borde 8890853028=28000000000268051136 := by
  rw [borde,borde,previo,siguiente]
  decide +kernel

theorem reducido_final :
    reducido 10439860590=16556256031846399572 ∧ reducido 10439860591=156549562413964969245 := by
  rw [reducido,reducido,antes,despues]
  decide +kernel

end CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos
#print axioms CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.previo
#print axioms CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.siguiente
#print axioms CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.antes
#print axioms CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.despues
#print axioms CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.tercios
#print axioms CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.reducido_final
