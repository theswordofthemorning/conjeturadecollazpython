import CodexBAvocetasLosDosPredecesoresDeUnaVisita

/- Codex B · R1364 · Avocetas. Comparar una sola visita con su menor preimagen decide el índice elegido. -/
namespace CodexBAvocetasUnaPruebaRecursivaPorIndice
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

theorem menor (h : iterar k x=y) (l : k≤d) : retro d y≤x := by
  induction d generalizing k y with
  | zero =>
    rw [show k=0 by omega,iterar] at h
    rw [cero,h]
  | succ d ih =>
    rw [paso]
    rcases Nat.eq_zero_or_pos k with e|e
    · rw [e,iterar] at h
      exact (min_le_left ..).trans h.ge
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    rw [sumar j 1 x,iterar,iterar,inversa] at h
    refine (min_le_right ..).trans ?_
    rcases h with a|⟨p,a⟩
    · exact (min_le_left ..).trans (ih a (by omega))
    rw [ite_eq_left p]
    exact (min_le_right ..).trans (ih a (by omega))

theorem minimo (n d : ℕ) :
    retro d (iterar d n)=n ↔ Vence d n := by
  constructor
  · intro a k l x t
    exact a.ge.trans (menor t l)
  intro v
  obtain ⟨k,l,h⟩ := alcanza d (iterar d n)
  exact le_antisymm (menor rfl le_rfl) (v k l _ h)

def elige (d i : ℕ) : Bool :=
  let n := i+2^d*(d+1)
  decide (retro d (iterar d n)=n)

theorem lectura (a : i<2^d) : elige d i=true ↔ Elegida d i := by
  have b := (pocos d i).trans (Nat.le_succ d)
  simp only [elige,decide_eq_true_eq,minimo,estable a (Nat.succ_pos d) b]

end CodexBAvocetasUnaPruebaRecursivaPorIndice
#print axioms CodexBAvocetasUnaPruebaRecursivaPorIndice.menor
#print axioms CodexBAvocetasUnaPruebaRecursivaPorIndice.minimo
#print axioms CodexBAvocetasUnaPruebaRecursivaPorIndice.lectura
