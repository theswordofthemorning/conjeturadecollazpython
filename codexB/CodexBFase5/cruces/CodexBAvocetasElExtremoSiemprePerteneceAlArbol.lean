import CodexBAvocetasUnaPruebaRecursivaPorIndice

/- Codex B · R1365 · Avocetas. La columna de todos unos es la única de peso máximo y está elegida a toda altura. -/
namespace CodexBAvocetasElExtremoSiemprePerteneceAlArbol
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

theorem mayor (l : k≤d) (x : ℕ) : 2^d*3^peso k x≤2^k*3^d := by
  have p := Nat.pow_le_pow_right (by decide : 0<3) (pocos k x)
  refine (Nat.mul_le_mul_left _ p).trans ?_
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,pow_add 3,mul_right_comm,mul_assoc (2^k) (3^k)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem borde (d : ℕ) : 2^d-1<2^d := Nat.sub_lt (by positivity) (by decide)

theorem unico (a : i<2^d) (t : peso d i=d) : i=2^d-1 := by
  have b : (pesados d d).card=1 := by rw [binomial,Nat.choose_self]
  obtain ⟨x,e⟩ := card_eq_one.mp b
  have g := (miembro d d i).mpr ⟨a,t⟩
  have h := (miembro d d _).mpr ⟨borde d,maximo d⟩
  rw [e,mem_singleton] at g h
  exact g.trans h.symm

theorem extremo (d : ℕ) : Elegida d (2^d-1) := by
  constructor
  · intro k l x _
    rw [maximo]
    exact mayor l x
  intro x a _
  rw [maximo] at a
  by_cases t : x<2^d
  · exact (unico t a).ge
  exact (borde d).le.trans (le_of_not_gt t)

theorem no_cero (a : Elegida d i) (p : 0<d) : 0< i := by
  have h := firme a.1 1 p
  by_contra! l
  rw [show i=0 by omega,peso,peso] at h
  norm_num at h

end CodexBAvocetasElExtremoSiemprePerteneceAlArbol
#print axioms CodexBAvocetasElExtremoSiemprePerteneceAlArbol.mayor
#print axioms CodexBAvocetasElExtremoSiemprePerteneceAlArbol.borde
#print axioms CodexBAvocetasElExtremoSiemprePerteneceAlArbol.unico
#print axioms CodexBAvocetasElExtremoSiemprePerteneceAlArbol.extremo
#print axioms CodexBAvocetasElExtremoSiemprePerteneceAlArbol.no_cero
