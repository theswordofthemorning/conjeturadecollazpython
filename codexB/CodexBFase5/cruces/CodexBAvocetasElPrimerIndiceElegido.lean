import CodexBAvocetasElExtremoSiemprePerteneceAlArbol

/- Codex B · R1366 · Avocetas. El mínimo de cada nivel se computa con una recursión finita y nunca decrece. -/
namespace CodexBAvocetasElPrimerIndiceElegido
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

def nivel (d : ℕ) := (range (2^d)).filter fun i=>elige d i=true

theorem pertenece (d i : ℕ) : i∈nivel d ↔ i<2^d ∧ Elegida d i := by
  rw [nivel,mem_filter,mem_range]
  exact and_congr_right fun a=>lectura a

theorem hay (d : ℕ) : (nivel d).Nonempty := ⟨_,(pertenece ..).mpr ⟨borde d,extremo d⟩⟩

def primero (d : ℕ) := (nivel d).min' (hay d)

theorem marca (d : ℕ) : primero d<2^d ∧ Elegida d (primero d) :=
  (pertenece ..).mp (min'_mem _ (hay d))

theorem menos (h : Elegida d n) : primero d≤n := by
  have l := arbol h le_rfl
  have g : n%2^d∈nivel d :=
    (pertenece ..).mpr ⟨Nat.mod_lt _ (by positivity),l⟩
  exact (min'_le _ _ g).trans (Nat.mod_le ..)

theorem creciente : Monotone primero := by
  intro j d h
  exact menos (hereda (marca d).2 h)

theorem positivo (l : 0<d) : 0<primero d := no_cero (marca d).2 l

end CodexBAvocetasElPrimerIndiceElegido
#print axioms CodexBAvocetasElPrimerIndiceElegido.pertenece
#print axioms CodexBAvocetasElPrimerIndiceElegido.hay
#print axioms CodexBAvocetasElPrimerIndiceElegido.marca
#print axioms CodexBAvocetasElPrimerIndiceElegido.menos
#print axioms CodexBAvocetasElPrimerIndiceElegido.creciente
#print axioms CodexBAvocetasElPrimerIndiceElegido.positivo
