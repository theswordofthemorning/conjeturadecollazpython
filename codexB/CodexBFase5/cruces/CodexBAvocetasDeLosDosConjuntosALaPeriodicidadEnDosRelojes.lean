import CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones

/- Codex B · R1679 · Avocetas. La base de 36 bits y un cruce completo de 44 bits bastan para 8 006 262 pasos en cada reloj. -/
namespace CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes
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
open CodexBAvocetasLasOnceTarifasQuePermitenCruzarOchoMillones (antes despues carga bordes tamano)
open CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes (tramo44 Censo)
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado)
open CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva (traslada)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)

theorem ocho (a : Datos36) (h : 2≤D) (v : D≤1484) (u : Censo 44 D) :
    Cuadrado 8006262 := by
  apply sube (tramo44 a h v u) (by decide : 0<11) tamano.2
  rw [bordes.1]
  omega

theorem plazos (a : Datos36) (h : 2≤D) (v : D≤1484) (u : Censo 44 D)
    (p : 1<n) (l : d≤8006262) (z : k≤8006262) (s : ℕ) :
    Mismas d k n (n+2^d*3^k*s) :=
  traslada (ocho a h v u) p l z s

end CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes
#print axioms CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.ocho
#print axioms CodexBAvocetasDeLosDosConjuntosALaPeriodicidadEnDosRelojes.plazos
