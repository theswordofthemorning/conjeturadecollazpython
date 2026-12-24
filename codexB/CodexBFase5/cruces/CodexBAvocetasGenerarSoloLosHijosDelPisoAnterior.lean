import CodexBAvocetasElPrimerIndiceElegido

/- Codex B · R1367 · Avocetas. Cada nuevo nivel es exactamente el filtro de los dos levantamientos de cada índice retenido. -/
namespace CodexBAvocetasGenerarSoloLosHijosDelPisoAnterior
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
open CodexBAvocetasElPrimerIndiceElegido (nivel pertenece)

theorem disyuncion (i d : ℕ) (a : i<2^(d+1)) :
    i=i%2^d ∨ i=i%2^d+2^d := by
  have h := Nat.mod_add_div i (2^d)
  rw [pow_succ,mul_comm] at a
  have v := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^d)).mpr a
  have aux : ∀n:ℕ,n<2 → n=0 ∨ n=1 := by omega
  rcases aux _ v with t|t
  · rw [t,mul_zero,add_zero] at h
    exact Or.inl h.symm
  rw [t,mul_one] at h
  exact Or.inr h.symm

theorem hijos (d : ℕ) : nivel (d+1)=
    (nivel d ∪ (nivel d).image (fun i=>i+2^d)).filter (fun i=>elige (d+1) i=true) := by
  ext i
  rw [pertenece,mem_filter]
  constructor
  · rintro ⟨a,h⟩
    have t := arbol h (Nat.le_succ d)
    have l := (pertenece d _).mpr ⟨Nat.mod_lt _ (by positivity : 0<2^d),t⟩
    refine ⟨?_,(lectura a).mpr h⟩
    rcases disyuncion i d a with e|e
    · exact mem_union_left _ (e.symm ▸ l)
    exact mem_union_right _ (mem_image.mpr ⟨_,l,e.symm⟩)
  rintro ⟨b,c⟩
  have a : i<2^(d+1) := by
    rw [pow_succ]
    rcases mem_union.mp b with l|l
    · have := ((pertenece ..).mp l).1
      omega
    obtain ⟨j,t,rfl⟩ := mem_image.mp l
    have := ((pertenece ..).mp t).1
    omega
  exact ⟨a,(lectura a).mp c⟩

end CodexBAvocetasGenerarSoloLosHijosDelPisoAnterior
#print axioms CodexBAvocetasGenerarSoloLosHijosDelPisoAnterior.disyuncion
#print axioms CodexBAvocetasGenerarSoloLosHijosDelPisoAnterior.hijos
