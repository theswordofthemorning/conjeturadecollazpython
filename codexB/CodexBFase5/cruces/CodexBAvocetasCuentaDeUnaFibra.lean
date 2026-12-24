import CodexBAvocetasCatalogoDeDestinos

/- Codex B · R738 · Avocetas. Se cuenta cada índice una vez, incluido el cero. El primer paso fijo de V lleva a 4+9i y no consume impares. -/
namespace CodexBAvocetasCuentaDeUnaFibra
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open Finset
open CodexBAvocetasDosArboles (arbol mas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def base (i : ℕ) := 4+9*i
def grupo (j w y : ℕ) := ((arbol true y j).filter fun x=>x%9=4 ∧ peso j x=w).image (·/9)
def cuenta (j w y : ℕ) := (grupo j w y).card

theorem miembro (j w y i : ℕ) : i∈grupo j w y ↔ Trazo j w (base i) y := by
  simp only [grupo,mem_image,mem_filter,mas,base]
  constructor
  · rintro ⟨x,⟨u,r,v⟩,rfl⟩
    rw [show 4+9*(x/9)=x by omega]
    exact ⟨u,v⟩
  rintro ⟨a,b⟩
  exact ⟨4+9*i,⟨a,by omega,b⟩,by omega⟩

theorem primero (j w y i : ℕ) : i∈grupo j w y ↔ Trazo (j+1) w (V i) y := by
  have a : T (V i)=base i := by
    unfold T V CodexBTodasLasClasesEnCadaLinea.linea base
    split <;> omega
  have b : V i%2=0 := by unfold V CodexBTodasLasClasesEnCadaLinea.linea;omega
  rw [miembro,Trazo,Trazo,iterar,peso,a,b,zero_add]

theorem inicial (w y : ℕ) : cuenta 0 w y=if y%9=4 ∧ w=0 then 1 else 0 := by
  have h : grupo 0 w y=if y%9=4 ∧ w=0 then {y/9} else ∅ := by
    ext i
    rw [miembro,Trazo,iterar,peso,base]
    split
    · rw [mem_singleton];omega
    exact ⟨fun h=>by omega,fun b=>False.elim (notMem_empty _ b)⟩
  rw [cuenta,h]
  split <;> simp

variable {j w y t h x : ℕ}

theorem incluye (f : Trazo t h x y) : grupo j w x ⊆ grupo (j+t) (w+h) y := by
  intro i a
  exact (miembro ..).mpr (junta ((miembro ..).mp a) f)

theorem disjuntos {v z : ℕ} (t : w≠v) : Disjoint (grupo j w y) (grupo j v z) := by
  apply disjoint_left.mpr
  intro i a b
  exact t (((miembro ..).mp a).2.symm.trans ((miembro ..).mp b).2)

end CodexBAvocetasCuentaDeUnaFibra
#print axioms CodexBAvocetasCuentaDeUnaFibra.miembro
#print axioms CodexBAvocetasCuentaDeUnaFibra.primero
#print axioms CodexBAvocetasCuentaDeUnaFibra.inicial
#print axioms CodexBAvocetasCuentaDeUnaFibra.incluye
#print axioms CodexBAvocetasCuentaDeUnaFibra.disjuntos
