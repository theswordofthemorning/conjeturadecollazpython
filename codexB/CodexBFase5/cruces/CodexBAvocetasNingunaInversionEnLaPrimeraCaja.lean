import CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor

/- Codex B · R1833 · Avocetas. El control de posibles inversiones sólo mira rivales a distancia d/3 y plazos por debajo del borde. -/
namespace CodexBAvocetasNingunaInversionEnLaPrimeraCaja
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

def control (H N : ℕ) := (List.range (N+1)).all fun a=>
  (List.range (H+1)).all fun d=>
    !(List.range d).all (fun i=>decide (2^i≤3^peso i a)) ||
    (List.range (d/3+1)).all fun j=>
      decide (a+j≤1) || (List.range (H+1)).all fun k=>
        decide (iterar k (a+j)≠iterar d a ∨ 2^d*3^peso k (a+j)≤2^k*3^peso d a)

theorem lista_libre (c : control H N=true) (u : 1<n) (w : n≤N) : ¬Vuelco H n := by
  rintro ⟨d,l,k,t,a,b,v,p,q,e,z⟩
  have r := radio v e z.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (p.trans q)
  have m := List.all_eq_true.mp c a (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp m d (List.mem_range.mpr (by omega))
  have s : ((List.range d).all (fun i=>decide (2^i≤3^peso i a)))=true :=
    List.all_eq_true.mpr (fun i x=>decide_eq_true (v i (List.mem_range.mp x)))
  simp only [s,Bool.not_true,Bool.false_or] at h
  have f := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  simp only [decide_eq_false (by omega : ¬a+j≤1),Bool.false_or] at f
  exact z.not_ge ((of_decide_eq_true (List.all_eq_true.mp f k
    (List.mem_range.mpr (by omega)))).resolve_left (not_not.mpr e))

theorem cuadrado (v : borde H≤N) (c : control H N=true) : Cuadrado H := by
  intro n p
  rcases le_or_gt n N with t|t
  · exact evita (lista_libre c p t)
  exact alta (v.trans_lt t) le_rfl le_rfl

end CodexBAvocetasNingunaInversionEnLaPrimeraCaja
#print axioms CodexBAvocetasNingunaInversionEnLaPrimeraCaja.lista_libre
#print axioms CodexBAvocetasNingunaInversionEnLaPrimeraCaja.cuadrado
