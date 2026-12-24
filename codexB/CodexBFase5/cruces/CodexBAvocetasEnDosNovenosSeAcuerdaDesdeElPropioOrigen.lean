import CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos

/- Codex B · R1836 · Avocetas. Acuerdo y periodicidad de encuentros reales en la franja, sin hipótesis hasta 301993 y con Rhin para todos los largos. -/
namespace CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen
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
open CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos (certificado mediano grande prueba_chica)
open CodexBAvocetasUnaLlegadaDeCadaLadoDelOrigen (orden)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (gana)

def Seguro (n H : ℕ) := ∀x,n≤x → ¬Vuelco H x

theorem cerrada (u : borde L<n) (l : H≤L) : Seguro n H := by
  rintro x z ⟨i,a,j,b,p,q,v,s,t,e,f⟩
  exact f.not_ge (orden (u.trans_le z) (a.trans l) (b.trans l) v s t e)

theorem anterior (u : 1<n) (l : H≤12) : Seguro n H := by
  intro x m z
  rcases le_or_gt x 76 with t|t
  · obtain ⟨i,a,j,b,p,q,c⟩ := z
    exact lista_libre examen (u.trans_le m) t ⟨i,a.trans l,j,b.trans l,p,q,c⟩
  exact cerrada (show borde 12<x by rw [doce];exact t) l x le_rfl z

theorem entero (u : 1<n) (v : franja d n) (t : d+2≤108) : Seguro n (d+2) := by
  rcases le_or_gt (d+2) 12 with l|l
  · exact anterior u l
  obtain ⟨H,b,c⟩ := prueba_chica v l t
  exact cerrada c b

theorem hasta_aqui (u : 1<n) (v : franja d n) (t : d+2≤301993) :
    Seguro n (d+2) := by
  rcases le_or_gt (d+2) 108 with l|l
  · exact entero u v l
  exact cerrada (sin_censo u v (by omega)) t

theorem completo (z : Rhin) (u : 1<n) (v : franja d n) : Seguro n (d+2) := by
  rcases le_or_gt (d+2) 108 with l|l
  · exact entero u v l
  obtain ⟨a,b⟩ := corte z u v (by omega)
  exact cerrada b a

theorem real (s : Seguro n H) (l : n≤x) : Acuerdo H H x := evita (s x l)

theorem traslada_todo (s : Seguro n H) (l : n≤x) (u : D≤H) (v : K≤H) (q : ℕ) :
    Mismas D K x (x+periodo D K*q) := by
  intro i a j b
  rw [real s (show n≤x+periodo D K*q by omega) i (a.trans u) j (b.trans v),
    real s l i (a.trans u) j (b.trans v)]
  exact gana a b

end CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen
#print axioms CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.cerrada
#print axioms CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.anterior
#print axioms CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.entero
#print axioms CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.hasta_aqui
#print axioms CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.completo
#print axioms CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.real
#print axioms CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.traslada_todo
