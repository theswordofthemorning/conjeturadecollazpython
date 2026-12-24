import CodexBAvocetasNingunaInversionEnLaPrimeraCaja

/- Codex B · R1834 · Avocetas. Se excluyen las inversiones de pendientes hasta doce pasos y se certifican dos bordes contiguos. -/
namespace CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
open CodexBAvocetasLaHipotesisDeRhinParaElCorte (Rhin)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde grado)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (esquina)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo alta)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado)
open CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra (inicial medio ultimo)
open CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos (antes despues demora)
open CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva (traslada)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco)
open CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo (evita)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste inversa)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay)
open CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente (perdida)
open CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores (Cerrada)
open CodexBAvocetasComprobarLaPerdidaSinEnumerarLosOrigenesDeLaGuia (Condicion)
open CodexBAvocetasLosTresUltimosLargosA44Bits (doble44)
open CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto (cima cumbre En)
open CodexBAvocetasMedirUnaPerdidaPorElInteriorYPorElUltimoPaso (franja)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z B C D E F G H K L M N P Q R : ℕ}
variable {α β θ ω : ℚ}
open CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes (certifica cubre periodo_desde minimo_cambio)
open CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer (dobla margen crece potencia perdida_necesaria)
open CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor (alta44 sin_censo doble_largo alcanza alto corte acuerdo_total)
open CodexBAvocetasLosRivalesQuePuedenGanar (radio)
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra (valor)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (lista)
open CodexBAvocetasUnaPruebaFinitaDelUltimoLargo (prueba fuera)
open CodexBAvocetasNingunaInversionEnLaPrimeraCaja (control lista_libre cuadrado)

theorem doce : borde 12=76 := by
  have c : Par 8 5 11 7 := by constructor <;> decide +kernel
  rw [valor c (by decide : 8≤12) (by decide : 11≤12) (by decide)]
  decide +kernel

theorem veintiseis : borde 26=641 := by
  have c : Par 8 5 19 12 := by constructor <;> decide +kernel
  rw [valor c (by decide : 8≤26) (by decide : 19≤26) (by decide)]
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem examen : control 12 76=true := by decide +kernel

theorem primero : Cuadrado 12 := cuadrado doce.le examen

end CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos
#print axioms CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos.doce
#print axioms CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos.veintiseis
#print axioms CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos.examen
#print axioms CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos.primero
