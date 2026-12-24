import CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer

/- Codex B · R1832 · Avocetas. A partir de 52 pasos se llega a 301993 sin censos externos. Con Rhin se cubre además el largo entero, sin límite superior. -/
namespace CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor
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

theorem alta44 (u : 1<n) (v : franja d n) (l : 52≤d+2) : 2^44<n := by
  by_contra! z
  obtain ⟨x,_,w⟩ := hay (d+1)
  have e := v.2
  rw [cumbre w] at e
  have t : Condicion true (2/9) d n := by
    rw [Condicion,ite_eq_left rfl]
    exact ⟨v.1,x,w,e⟩
  have k := doble44.2 n u z d t
  omega

theorem sin_censo (u : 1<n) (v : franja d n) (l : 52≤d+2) : borde 301993<n := by
  rw [antes]
  exact lt_trans (by decide) (alta44 u v l)

theorem doble_largo (p : 10≤m) : 60*m+69≤(2:ℕ)^m := by
  induction m, p using Nat.le_induction with
  | base => decide
  | succ i _ ih =>
    rw [pow_succ]
    omega

theorem alcanza (l : 610≤d+2) :
    10≤(d-8)/60 ∧ 2*(30*((d-8)/60)+4)≤d ∧ d+2≤(2:ℕ)^((d-8)/60) := by
  have p : 10≤(d-8)/60 := by omega
  have q := doble_largo p
  omega

def alto (d : ℕ) := max 301993 (2^((d-8)/60))

theorem corte (z : Rhin) (u : 1<n) (v : franja d n) (l : 52≤d+2) :
    d+2≤alto d ∧ borde (alto d)<n := by
  have s := sin_censo u v l
  by_cases g : 610≤d+2
  · obtain ⟨p,a,b⟩ := alcanza g
    have t : borde (2^((d-8)/60))<n :=
      potencia z (by omega) (by omega : 2≤2^((d-8)/60)) u (by decide) v (by norm_num) a
    refine ⟨b.trans (le_max_right ..),?_⟩
    unfold alto
    rcases le_total 301993 (2^((d-8)/60)) with x|x
    · rw [max_eq_right x]
      exact t
    rw [max_eq_left x]
    exact s
  have a : (d-8)/60≤10 := by omega
  have x : 2^((d-8)/60)≤301993 :=
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) a).trans (by decide)
  rw [alto,max_eq_left x]
  exact ⟨by omega,s⟩

theorem acuerdo_total (z : Rhin) (u : 1<n) (v : franja d n) (l : 52≤d+2) :
    Acuerdo (d+2) (d+2) n := by
  obtain ⟨a,b⟩ := corte z u v l
  exact alta b a a

end CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor
#print axioms CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.alta44
#print axioms CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.sin_censo
#print axioms CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.doble_largo
#print axioms CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.alcanza
#print axioms CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.corte
#print axioms CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.acuerdo_total
