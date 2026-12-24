import CodexBAvocetasAjusteDeParidad

/- Codex B · R687 · Avocetas. Se enumeran exactamente todos los antecedentes de un punto en tiempo dado, tanto para T como para el mapa reflejado. Los hijos no se solapan. -/
namespace CodexBAvocetasDosArboles
open Salidas (T iterar)
open CodexBAvocetasReflejo (menos retro)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar CodexBAvocetasReflejo.retro

def mapa (s : Bool) (x : ℕ) := if s then T x else menos x
def acepta (s : Bool) (y : ℕ) := y%3=if s then 2 else 1
instance (s : Bool) (y : ℕ) : Decidable (acepta s y) := by unfold acepta;infer_instance
def impar (s : Bool) (y : ℕ) := if s then (2*y-1)/3 else (2*y+1)/3
def hijos (s : Bool) (y : ℕ) : Finset ℕ :=
  insert (2*y) (if acepta s y then {impar s y} else ∅)

def arbol (s : Bool) (y : ℕ) : ℕ → Finset ℕ
  | 0 => {y}
  | n+1 => (arbol s y n).biUnion (hijos s)

variable {s : Bool} {x y z : ℕ}

theorem ramas (s : Bool) (x y : ℕ) :
    x∈hijos s y ↔ x=2*y ∨ (acepta s y ∧ x=impar s y) := by
  by_cases h : acepta s y <;> simp [hijos,h]

theorem padres (s : Bool) (x y : ℕ) : x∈hijos s y ↔ mapa s x=y := by
  rw [ramas]
  cases s <;> simp only [mapa,acepta,impar,Bool.false_eq_true,ite_false,ite_true,T,menos] <;>
    split <;> omega

theorem disjuntos (s : Bool) (g : y≠z) : Disjoint (hijos s y) (hijos s z) := by
  apply Finset.disjoint_left.mpr
  intro x a b
  exact g (((padres ..).mp a).symm.trans ((padres ..).mp b))

theorem sube (s : Bool) (n x y : ℕ) :
    x∈arbol s y (n+1) ↔ mapa s x∈arbol s y n := by
  simp only [arbol,Finset.mem_biUnion,padres]
  exact ⟨fun ⟨_,u,e⟩=>e.symm ▸ u,fun v=>⟨_,v,rfl⟩⟩

theorem mas (n x y : ℕ) : x∈arbol true y n ↔ iterar n x=y := by
  induction n generalizing x with
  | zero => simp [arbol,iterar]
  | succ n ih => rw [sube,ih,iterar];rfl

theorem reflejo (n x y : ℕ) : x∈arbol false y n ↔ retro n x=y := by
  induction n generalizing x with
  | zero => simp [arbol,retro]
  | succ n ih => rw [sube,ih,retro];rfl

end CodexBAvocetasDosArboles
#print axioms CodexBAvocetasDosArboles.ramas
#print axioms CodexBAvocetasDosArboles.padres
#print axioms CodexBAvocetasDosArboles.disjuntos
#print axioms CodexBAvocetasDosArboles.sube
#print axioms CodexBAvocetasDosArboles.mas
#print axioms CodexBAvocetasDosArboles.reflejo
