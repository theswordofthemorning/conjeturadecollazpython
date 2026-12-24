import CodexBAvocetasQuitarElPrefijoQuePierdePendiente

/- Codex B · R1605 · Avocetas. Si todos los orígenes hasta n más un tercio de H cruzan el nivel uno en el plazo, toda victoria por pendiente antes de H admite un socio en como máximo H pasos. -/
namespace CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente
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

theorem acorta (p : Previa d n) (l : d≤H) (b : ∀x≤n+H/3,Cruza H x)
    (v : Mejor n d k) : ∃j≤min k H,Mejor n d j := by
  classical
  have a : ∃j,Mejor n d j := ⟨_,v⟩
  have u := Nat.find_spec a
  refine ⟨_,le_min (Nat.find_min' a v) ?_,u⟩
  by_contra! g
  obtain ⟨x,e,t⟩ := u
  have f : 2^Nat.find a*3^peso d n≤2^d*3^peso (Nat.find a) x :=
    t.elim (fun z=>z.le) (fun z=>z.1.le)
  have c := radio p e f
  obtain ⟨j,h,w⟩ := b x (by omega)
  obtain ⟨r,s,q⟩ := corta w (h.trans g.le) e f
  exact (Nat.find_min a s) q

theorem corta_rival (l : D≤H) (b : ∀x≤n+H/3,Cruza H x)
    (v : Gana n D K) : Gana n D (min K H) := by
  by_contra t
  obtain ⟨d,h,k,g,w⟩ := v
  have p : Previa d n := fun j u=>primero t j (u.trans_le h)
  obtain ⟨s,u,q⟩ := acorta p (h.trans l) b w
  exact t ⟨d,h,s,u.trans (min_le_min g le_rfl),q⟩

end CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente
#print axioms CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente.acorta
#print axioms CodexBAvocetasUnPlazoParaTodosLosRivalesPorPendiente.corta_rival
