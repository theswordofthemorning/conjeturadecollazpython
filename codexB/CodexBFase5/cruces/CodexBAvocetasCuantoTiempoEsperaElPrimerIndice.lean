import CodexBAvocetasGenerarSoloLosHijosDelPisoAnterior

/- Codex B · R1368 · Avocetas. Si las órbitas se repiten, el mínimo supera cada entero en una fecha finita. -/
namespace CodexBAvocetasCuantoTiempoEsperaElPrimerIndice
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasOchoPasosYPesoSinCota (maximo)
open CodexBAvocetasLasDosContribucionesAUnPeso (pesados miembro)
open CodexBAvocetasCuantasPalabrasTienenCadaPeso (binomial)
open CodexBAvocetasGanarPorLaPendiente (Domina)
open CodexBAvocetasTodoPrefijoDeUnRecord (firme)
open CodexBAvocetasLaCopiaMenorDelRecord (Elegida test)
open CodexBAvocetasElArbolDeLosIndicesElegidos (hereda arbol caracteriza)
open CodexBAvocetasLasCopiasAltasSonLasMenores (Vence todas)
open CodexBAvocetasElUmbralDeLasCopiasAltas (estable)
open CodexBAvocetasLasVisitasDeUnaOrbitaSinRepeticion (Libre)
open CodexBAvocetasElIndiceQueNuncaSeDescarta (Permanente)
open CodexBAvocetasRamasDeCerosYOrbitasInyectivas (fuga dual)
open Finset Filter Topology
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLosDosPredecesoresDeUnaVisita (retro cero paso inversa alcanza)
open CodexBAvocetasUnaPruebaRecursivaPorIndice (menor elige lectura)
open CodexBAvocetasElExtremoSiemprePerteneceAlArbol (borde extremo no_cero)
open CodexBAvocetasElPrimerIndiceElegido (nivel pertenece primero marca menos creciente positivo)

theorem recorta (h : ∀n,0<n → ¬Libre n) (M : ℕ) :
    ∃d, ∀x≤M, ¬Elegida d x := by
  induction M with
  | zero =>
    exact ⟨1,fun x l v=>by have := no_cero v (by decide);omega⟩
  | succ M ih =>
    obtain ⟨d,a⟩ := ih
    obtain ⟨e,b⟩ := dual.mp h (M+1) (by omega)
    refine ⟨max d e,fun x t g=>?_⟩
    rcases eq_or_lt_of_le t with l|l
    · subst x
      exact b (hereda g (le_max_right ..))
    exact a x (by omega) (hereda g (le_max_left ..))

theorem umbral (M d : ℕ) : M<primero d ↔ ∀x≤M, ¬Elegida d x := by
  constructor
  · intro l x a t
    have := menos t
    omega
  intro h
  exact lt_of_not_ge (fun v=>h _ v (marca d).2)

theorem avanza :
    (∀n,0<n → ¬Libre n) ↔ ∀M,∃d,M<primero d := by
  constructor
  · intro h M
    obtain ⟨d,a⟩ := recorta h M
    exact ⟨d,(umbral ..).mpr a⟩
  intro h n p v
  obtain ⟨x,_,t⟩ := fuga.mp ⟨n,p,v⟩
  obtain ⟨d,l⟩ := h x
  exact l.not_ge (menos (t d))

theorem limite :
    (∀n,0<n → ¬Libre n) ↔ Tendsto primero atTop atTop := by
  rw [avanza,tendsto_atTop]
  constructor
  · intro h M
    obtain ⟨d,v⟩ := h M
    exact eventually_atTop.2 ⟨d,fun e l=>v.le.trans (creciente l)⟩
  intro h M
  obtain ⟨d,t⟩ := eventually_atTop.1 (h (M+1))
  exact ⟨d,t _ le_rfl⟩

end CodexBAvocetasCuantoTiempoEsperaElPrimerIndice
#print axioms CodexBAvocetasCuantoTiempoEsperaElPrimerIndice.recorta
#print axioms CodexBAvocetasCuantoTiempoEsperaElPrimerIndice.umbral
#print axioms CodexBAvocetasCuantoTiempoEsperaElPrimerIndice.avanza
#print axioms CodexBAvocetasCuantoTiempoEsperaElPrimerIndice.limite
