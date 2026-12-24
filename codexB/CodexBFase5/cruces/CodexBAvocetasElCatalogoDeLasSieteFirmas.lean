import CodexBAvocetasLosComienzosQueSeReordenan

/- Codex B · R1005 · Avocetas. Toda firma sin comienzo favorable tiene peso nulo, peso uno o uno de los seis bordes superiores. -/
namespace CodexBAvocetasElCatalogoDeLasSieteFirmas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasElPrimerParAntesDeUnImpar (Inicio Favorable Buena alarga inicio conserva rompe todos)
open CodexBAvocetasLosDosExtremosDeUnaFirma (U V fin mitad par non extiende divide cambia vacia llena inicial)
open CodexBAvocetasLosComienzosQueSeReordenan (vuelve solo fila intermedio siguiente seis)

def Borde (d w y : ℕ) :=
  1≤w ∧ ∃ k, (w=1 ∨ k<3) ∧
    ((d=w+2*k ∧ y=U w) ∨ (d=w+2*k+1 ∧ y=V w))

def Lista (d w y : ℕ) := (w=0 ∧ y=0) ∨ Borde d w y ∨ Buena d w y

theorem nace (d : ℕ) : Lista (d+1) 1 (U 1) := by
  rcases Nat.mod_two_eq_zero_or_one d with h|h
  · exact .inr (.inl ⟨le_rfl,d/2,.inl rfl,.inl ⟨by omega,rfl⟩⟩)
  exact .inr (.inr (by rw [show d+1=2*(d/2)+2 by omega]; exact solo _))

theorem prolonga (g : 1≤w) (e : w=1 ∨ k<3) : Lista (w+2*k+1) (w+1) (U (w+1)) := by
  by_cases h : k<3
  · exact .inr (.inl ⟨by omega,k,.inr h,.inl ⟨by omega,rfl⟩⟩)
  have v : w=1 := by omega
  rw [v,show 1+2*k+1=2*(k-3)+8 by omega]
  exact .inr (.inr (seis _))

theorem paso (l : Lista d w y) (p : Paso w y b z) (r : b≤1) : Lista (d+1) (w+b) z := by
  rcases l with ⟨rfl,rfl⟩|⟨g,k,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|h
  · interval_cases b
    · exact .inl ⟨rfl,unica p (by rw [par];decide)⟩
    rw [unica p (show Paso 0 0 1 (U 1) by rw [non];decide)]
    exact nace d
  · interval_cases b
    · exact .inr (.inl ⟨g,k,e,.inr ⟨rfl,unica p (divide w)⟩⟩)
    rw [unica p (extiende w)]
    exact prolonga g e
  · interval_cases b
    · by_cases c : w=1
      · subst w
        exact .inr (.inl ⟨le_rfl,k+1,.inl rfl,.inl ⟨by omega,unica p vuelve⟩⟩)
      exact .inr (.inr (intermedio (by omega) p k))
    exact .inr (.inr (siguiente g p k))
  exact .inr (.inr (conserva h p))

theorem clasifica (h : Firma d i w y) : Lista d w y := by
  induction d generalizing i w y with
  | zero =>
    have a := ancho h
    have b := limite h
    rw [show w=0 by omega,pow_zero] at b
    exact .inl ⟨by omega,by omega⟩
  | succ d ih =>
    obtain ⟨j,u,x,b,t,p,rfl,r,_⟩ := baja h
    exact paso (ih t) p r

end CodexBAvocetasElCatalogoDeLasSieteFirmas
#print axioms CodexBAvocetasElCatalogoDeLasSieteFirmas.nace
#print axioms CodexBAvocetasElCatalogoDeLasSieteFirmas.prolonga
#print axioms CodexBAvocetasElCatalogoDeLasSieteFirmas.paso
#print axioms CodexBAvocetasElCatalogoDeLasSieteFirmas.clasifica
