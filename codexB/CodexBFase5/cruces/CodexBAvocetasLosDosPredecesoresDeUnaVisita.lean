import CodexBAvocetasUnaFugaDariaInfinitasRamas

/- Codex B · R1363 · Avocetas. Se calcula el menor origen sin enumerar las copias de cada firma. -/
namespace CodexBAvocetasLosDosPredecesoresDeUnaVisita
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

def retro : ℕ → ℕ → ℕ
| 0,y=>y
| d+1,y=>min y (min (retro d (2*y)) (if y%3=2 then retro d (2*y/3) else y))

theorem cero (y : ℕ) : retro 0 y=y := rfl

theorem paso (d y : ℕ) : retro (d+1) y=
    min y (min (retro d (2*y)) (if y%3=2 then retro d (2*y/3) else y)) := rfl

theorem inversa (x y : ℕ) : T x=y ↔ x=2*y ∨ (y%3=2 ∧ x=2*y/3) := by
  rw [T]
  split_ifs <;> omega

theorem alcanza (d y : ℕ) : ∃k≤d, iterar k (retro d y)=y := by
  induction d generalizing y with
  | zero => exact ⟨0,le_rfl,by rw [cero,iterar]⟩
  | succ d ih =>
    have h (x : ℕ) (a : T x=y) : ∃k≤d+1,iterar k (retro d x)=y := by
      obtain ⟨j,t,e⟩ := ih x
      exact ⟨j+1,by omega,by rw [sumar,e,iterar,iterar,a]⟩
    have b : ∃k≤d+1, iterar k y=y := ⟨0,Nat.zero_le _,by rw [iterar]⟩
    have c := h (2*y) ((inversa ..).mpr (Or.inl rfl))
    rw [paso]
    have f : ∃k≤d+1,iterar k (if y%3=2 then retro d (2*y/3) else y)=y := by
      split_ifs with a
      · exact h _ ((inversa ..).mpr (Or.inr ⟨a,rfl⟩))
      exact b
    rcases min_choice y (min (retro d (2*y)) (if y%3=2 then retro d (2*y/3) else y)) with e|e
    · rwa [e]
    rw [e]
    rcases min_choice (retro d (2*y)) (if y%3=2 then retro d (2*y/3) else y) with g|g
    · rwa [g]
    rwa [g]

end CodexBAvocetasLosDosPredecesoresDeUnaVisita
#print axioms CodexBAvocetasLosDosPredecesoresDeUnaVisita.cero
#print axioms CodexBAvocetasLosDosPredecesoresDeUnaVisita.paso
#print axioms CodexBAvocetasLosDosPredecesoresDeUnaVisita.inversa
#print axioms CodexBAvocetasLosDosPredecesoresDeUnaVisita.alcanza
