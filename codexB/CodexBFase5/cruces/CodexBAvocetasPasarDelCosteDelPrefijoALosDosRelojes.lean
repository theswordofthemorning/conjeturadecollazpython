import CodexBAvocetasElPlazoExactoDeCualquierBloqueDeTablas

/- Codex B · R1830 · Avocetas. Un presupuesto cumplido por un solo prefijo certifica el acuerdo de todos los rectángulos de un cuadrado para ese origen y los mayores. -/
namespace CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes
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

theorem certifica (u : 1<n) (g : 0<k) (v : En (d+1) ω n) (t : 9*ω≤(k:ℚ))
    (a : k*(2*L+2)≤d) (b : 3*borde H+k*(2*L+2)+2≤2^L) : borde H<n := by
  obtain ⟨x,_,w⟩ := hay (d+1)
  have p := v.2
  rw [cumbre w] at p
  have z := CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.borde
    u g (d:=d) v.1 w (by linarith) a
  omega

theorem cubre (l : borde H<n) (m : n≤x) : Acuerdo H H x :=
  alta (l.trans_le m) le_rfl le_rfl

theorem periodo_desde (l : borde H<n) (m : n≤x) (a : D≤H) (b : K≤H) (q : ℕ) :
    Mismas D K x (x+periodo D K*q) ∧
    (Esquina (x+periodo D K*q) D K ↔ Esquina x D K) :=
  ⟨fun _ s _ t=>desde (l.trans_le m) a b s t q,esquina (l.trans_le m) a b le_rfl le_rfl q⟩

theorem minimo_cambio (u : 1<n) (g : 0<k) (l : n≤borde H) (v : Previa (d+2) n)
    (a : k*(2*L+2)≤d) (b : 3*borde H+k*(2*L+2)+2≤2^L) :
    (k:ℚ)<9*(cima (d+1)-coste (d+2) n) := by
  obtain ⟨x,_,w⟩ := hay (d+1)
  rw [cumbre w]
  exact perdida u g v w a (by omega)

end CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes
#print axioms CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes.certifica
#print axioms CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes.cubre
#print axioms CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes.periodo_desde
#print axioms CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes.minimo_cambio
