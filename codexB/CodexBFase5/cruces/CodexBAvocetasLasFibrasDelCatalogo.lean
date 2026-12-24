import CodexBAvocetasCadaPesoEsUnCuasipolinomio

/- Codex B · R744 · Avocetas. Con el bit apagado, los índices de una fecha positiva son la unión disjunta de las fibras de la lista. Se incluye el índice cero. -/
namespace CodexBAvocetasLasFibrasDelCatalogo
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open Finset
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasDelBitAlTramo (Acierto bit equiv)
open CodexBAvocetasLaParteBaja (Dato)
open CodexBAvocetasCatalogoDeDestinos (catalogo entrada criterio)
open CodexBAvocetasCuatroPorImpar (cabe)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

instance (g M p q j i : ℕ) : Decidable (Acierto g M p q j i) := by unfold Acierto;infer_instance

def indices (g M p q j : ℕ) := (range (2^(j+g))).filter (Acierto g M p q j)
def total (g M p q j : ℕ) := (indices g M p q j).card
def lista (g M p q : ℕ) := (catalogo g M p q).toFinset

variable {g M p q j w y i : ℕ}

theorem dato (a : Dato g M p q w y) : grupo j w y ⊆ indices g M p q (j+1) := by
  intro i h
  have t := (primero ..).mp h
  refine mem_filter.mpr ⟨mem_range.mpr (cabe t ((Nat.le_add_right ..).trans_lt a.derecha)),?_⟩
  rwa [equiv,t.1,t.2]

theorem todos (u : bit g M p q=false) (j : ℕ) :
    indices g M p q (j+1)=(lista g M p q).biUnion fun b=>grupo j b.1 b.2 := by
  ext i
  rw [mem_biUnion]
  constructor
  · intro a
    have t := (criterio u ..).mp (mem_filter.mp a).2
    exact ⟨(_, _),List.mem_toFinset.mpr t,(primero ..).mpr ⟨rfl,rfl⟩⟩
  rintro ⟨⟨w,y⟩,h,a⟩
  exact dato ((entrada ..).mp (List.mem_toFinset.mp h)).2 a

theorem separadas (S : Finset (ℕ × ℕ)) (j : ℕ) :
    (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun b=>grupo j b.1 b.2) := by
  intro a _ b _ v
  apply disjoint_left.mpr
  intro i h t
  obtain ⟨e,f⟩ := (miembro ..).mp h
  obtain ⟨u,z⟩ := (miembro ..).mp t
  exact v (Prod.ext (f.symm.trans z) (e.symm.trans u))

theorem suma (u : bit g M p q=false) (j : ℕ) :
    total g M p q (j+1)=∑ b ∈ lista g M p q,cuenta j b.1 b.2 := by
  rw [total,todos u,card_biUnion (separadas _ j)]
  rfl

end CodexBAvocetasLasFibrasDelCatalogo
#print axioms CodexBAvocetasLasFibrasDelCatalogo.dato
#print axioms CodexBAvocetasLasFibrasDelCatalogo.todos
#print axioms CodexBAvocetasLasFibrasDelCatalogo.separadas
#print axioms CodexBAvocetasLasFibrasDelCatalogo.suma
