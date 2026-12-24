import CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos

/- Codex B · R1835 · Avocetas. Se controlan todos los largos de 13 a 51 con dos filtros de prefijos, sin presupuestos de cálculo externos. -/
namespace CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos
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
open CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos (doce veintiseis examen primero)

theorem certificado (v : franja d n) : Cerrada d n (2/9) := by
  obtain ⟨x,_,a⟩ := hay (d+1)
  have z := v.2
  rw [cumbre a] at z
  exact ⟨v.1,x,a,z⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem mediano (v : franja d n) (h : 13≤d+2) : 641<n := by
  by_contra! p
  have w : prueba true (2/9) 641 3 11 20=true := by decide +kernel
  have g : Condicion true (2/9) d n := certificado v
  have t : 20≤d := fuera w (by decide) (by norm_num) p g (by omega)
  have z := CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.todas
    (K:=3) p (by decide : 641<2^20) t (by norm_num) (certificado v)
  rw [show lista 641 3 20=[] by decide +kernel] at z
  contradiction

theorem grande (v : franja d n) (h : 27≤d+2) : 17244<n := by
  by_contra! p
  have z := CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.todas
    (K:=3) p (by decide : 17244<2^25) (by omega : 25≤d) (by norm_num) (certificado v)
  rw [show lista 17244 3 25=[] by decide +kernel] at z
  contradiction

theorem prueba_chica (v : franja d n) (h : 13≤d+2) (l : d+2≤108) :
    ∃H,d+2≤H ∧ borde H<n := by
  rcases le_or_gt (d+2) 26 with p|p
  · exact ⟨26,p,by rw [veintiseis];exact mediano v h⟩
  exact ⟨108,l,by rw [inicial];exact grande v p⟩

end CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos
#print axioms CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos.certificado
#print axioms CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos.mediano
#print axioms CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos.grande
#print axioms CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos.prueba_chica
