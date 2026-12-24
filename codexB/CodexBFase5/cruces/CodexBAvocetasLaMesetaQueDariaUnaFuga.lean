import CodexBAvocetasCuantoTiempoEsperaElPrimerIndice

/- Codex B · R1369 · Avocetas. La fuga equivale al bloqueo definitivo del primer índice, que en ese caso es permanente y tiene órbita inyectiva. -/
namespace CodexBAvocetasLaMesetaQueDariaUnaFuga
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
open CodexBAvocetasCuantoTiempoEsperaElPrimerIndice (avanza)

theorem constante (h : ∀d≥e,primero d=x) :
    0<x ∧ Permanente x ∧ Libre x := by
  have p : 0<x := by
    rw [←h (e+1) (by omega)]
    exact positivo (by omega)
  have r : Permanente x := by
    intro d
    have t := (marca (max e d)).2
    rw [h _ (le_max_left ..)] at t
    exact hereda t (le_max_right ..)
  exact ⟨p,r,CodexBAvocetasUnaRepeticionDescartaLaRama.inyectiva p r⟩

theorem meseta (h : ∀d,primero d≤M) :
    ∃x e, ∀d≥e, primero d=x := by
  induction M with
  | zero => exact ⟨0,0,fun d _=>Nat.eq_zero_of_le_zero (h d)⟩
  | succ M ih =>
    by_cases u : ∃e,primero e=M+1
    · obtain ⟨e,t⟩ := u
      exact ⟨M+1,e,fun d l=>(h d).antisymm (t ▸ creciente l)⟩
    exact ih fun d=>by have a := h d;have b : primero d≠M+1 := fun t=>u ⟨d,t⟩;omega

theorem detiene : (∃n,0<n ∧ Libre n) ↔ ∃x e, ∀d≥e, primero d=x := by
  constructor
  · intro h
    obtain ⟨x,_,a⟩ := fuga.mp h
    exact meseta (M:=x) (fun d=>menos (a d))
  rintro ⟨x,e,h⟩
  exact ⟨x,(constante h).1,(constante h).2.2⟩

theorem menor_de_todas (h : ∀d≥e,primero d=x) (a : Permanente y) : x≤y := by
  rw [←h e le_rfl]
  exact menos (a e)

end CodexBAvocetasLaMesetaQueDariaUnaFuga
#print axioms CodexBAvocetasLaMesetaQueDariaUnaFuga.constante
#print axioms CodexBAvocetasLaMesetaQueDariaUnaFuga.meseta
#print axioms CodexBAvocetasLaMesetaQueDariaUnaFuga.detiene
#print axioms CodexBAvocetasLaMesetaQueDariaUnaFuga.menor_de_todas
