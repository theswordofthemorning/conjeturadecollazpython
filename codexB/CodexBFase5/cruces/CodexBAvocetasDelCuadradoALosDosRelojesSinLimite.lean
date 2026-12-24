import CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente

/- Codex B · R1606 · Avocetas. El acuerdo en el cuadrado y algunos cruces de coeficiente hasta un límite finito garantizan el acuerdo para todos los pares de plazos. -/
namespace CodexBAvocetasDelCuadradoALosDosRelojesSinLimite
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

def Total (n : ℕ) := ∀D K,Dentro n D K ↔ Gana n D K

theorem completo (h : 2≤H) (p : 1<n) (a : Acuerdo H H n) (v : Baja H n)
    (b : ∀x,1<x → x<n → Baja H x) (c : ∀x≤n+H/3,Cruza H x) : Total n := by
  intro D K
  rcases le_total D H with l|l
  · constructor
    · intro t
      obtain ⟨d,r,k,q,w⟩ := (a D l _ (min_le_right ..)).mp (corta_real h p b t)
      exact ⟨d,r,k,q.trans (min_le_left ..),w⟩
    intro t
    exact crece ((a D l _ (min_le_right ..)).mpr (corta_rival l c t)) le_rfl (min_le_left ..)
  have t := primer_descenso.mpr v
  obtain ⟨d,r,k,q,w⟩ := (a H le_rfl 0 (Nat.zero_le _)).mp t
  exact iff_of_true (crece t l (Nat.zero_le _)) ⟨d,r.trans l,k,q.trans (Nat.zero_le _),w⟩

theorem limita (h : Total n) (D K : ℕ) : Acuerdo D K n :=
  fun d _ k _=>h d k

end CodexBAvocetasDelCuadradoALosDosRelojesSinLimite
#print axioms CodexBAvocetasDelCuadradoALosDosRelojesSinLimite.completo
#print axioms CodexBAvocetasDelCuadradoALosDosRelojesSinLimite.limita
