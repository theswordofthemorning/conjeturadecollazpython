import CodexBAvocetasDelCuadradoALosDosRelojesSinLimite

/- Codex B · R1607 · Avocetas. El acuerdo en un cuadrado para todos los orígenes se convierte en acuerdo a todos los plazos para un intervalo de orígenes. El borde permite volver a un cuadrado mayor. -/
namespace CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta anclas)
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (copia encima corta)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosRivalesQuePuedenGanar (radio)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasCuantosRivalesExigeCompararPendientes (hasta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja mejora coeficiente primer_descenso equivalen primero)
open CodexBAvocetasComoAcortarLaEsperaDeUnSocioReal (corta_real)
open CodexBAvocetasQuitarElPrefijoQuePierdePendiente (corta)
open CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente (corta_rival)
open CodexBAvocetasDelCuadradoALosDosRelojesSinLimite (Total completo limita)

def Cuadrado (H : ℕ) := ∀n,1<n → Acuerdo H H n
def Tramo (L : ℕ) := ∀n,1<n → n≤L → Total n

theorem finito (t : ∀n,1<n → n≤borde H → Acuerdo H H n) : Cuadrado H := by
  intro n p
  exact (le_or_gt n (borde H)).elim (t n p) (fun a=>alta a le_rfl le_rfl)

theorem amplia (t : Tramo L) (a : borde H≤L) : Cuadrado H :=
  finito fun n p l=>limita (t n p (l.trans a)) _ _

theorem intervalo (h : 2≤H) (t : Cuadrado H)
    (c : ∀x≤L+H/3,Cruza H x) : Tramo L := by
  have u (x : ℕ) (p : 1<x) (l : x≤L) : Baja H x :=
    (equivalen (t x p) le_rfl).mpr (c x (by omega))
  intro n p l
  exact completo h p (t n p) (u n p l)
    (fun x a b=>u x a (b.le.trans l)) (fun x a=>c x (by omega))

theorem paso (h : 2≤H) (t : Cuadrado H)
    (c : ∀x≤borde K+H/3,Cruza H x) : Cuadrado K :=
  amplia (intervalo h t c) le_rfl

end CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero
#print axioms CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.finito
#print axioms CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.amplia
#print axioms CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.intervalo
#print axioms CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero.paso
