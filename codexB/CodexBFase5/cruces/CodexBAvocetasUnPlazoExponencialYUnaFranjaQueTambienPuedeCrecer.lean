import CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes

/- Codex B · R1831 · Avocetas. Supuesto Rhin, el acuerdo cubre hasta dos elevado a m desde k por (30m+4) pasos interiores a pérdida k/9. -/
namespace CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer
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

theorem dobla (m : ℕ) : (2^m:ℕ)^15=2^(15*m) := by
  rw [←pow_mul,mul_comm]

theorem margen (p : 0<m) : 30*m+6≤(2:ℕ)^(14*m) := by
  induction m, p using Nat.le_induction with
  | base => decide
  | succ i _ ih =>
    rw [Nat.mul_add 14,pow_add]
    norm_num
    omega

theorem crece (z : Rhin) (p : 0<m) (a : k≤2^m) (g : 0<k) :
    3*borde (2^m)+k*(2*(15*m+1)+2)+2≤2^(15*m+1) := by
  have t := grado z (2^m)
  rw [dobla] at t
  have u := Nat.mul_le_mul a (margen p)
  rw [←pow_add,show m+14*m=15*m by omega] at u
  rw [pow_succ,show 2*(15*m+1)+2=30*m+4 by omega,Nat.mul_add k]
  rw [Nat.mul_add k] at u
  omega

theorem potencia (z : Rhin) (p : 0<m) (a : k≤2^m) (u : 1<n) (g : 0<k)
    (v : En (d+1) ω n) (t : 9*ω≤(k:ℚ)) (l : k*(30*m+4)≤d) :
    borde (2^m)<n := by
  refine certifica u g v t ?_ (crece z p a g)
  rwa [show 2*(15*m+1)+2=30*m+4 by omega]

theorem perdida_necesaria (z : Rhin) (p : 0<m) (a : k≤2^m) (u : 1<n) (g : 0<k)
    (v : Previa (d+2) n) (l : k*(30*m+4)≤d) (e : ¬Acuerdo (2^m) (2^m) n) :
    (k:ℚ)<9*(cima (d+1)-coste (d+2) n) := by
  have t : n≤borde (2^m) := le_of_not_gt (fun f=>e (cubre f le_rfl))
  refine minimo_cambio u g t v ?_ (crece z p a g)
  rwa [show 2*(15*m+1)+2=30*m+4 by omega]

end CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer
#print axioms CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer.dobla
#print axioms CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer.margen
#print axioms CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer.crece
#print axioms CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer.potencia
#print axioms CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer.perdida_necesaria
