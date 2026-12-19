import PrimeraRama

/-!
  Las ramas se separan por su distancia al primer aterrizaje común.
  La raíz de cada subárbol tampoco reaparece en sus ramas.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}
open FourRoute CollatzPosDens.Level.FixedTime
variable {F : ℕ → Finset ℕ}

def Interior (a k x : ℕ) : Prop :=
  ∃ r s c, Nodo a x r s c ∧ 2^s < 2^(5*k)*3^r

def Lote (a k x : ℕ) (S : Finset ℕ) :=
  ∀ y∈S, Interior a k y ∧ ∃ i, Sobre a y x i

def familia (a k x c : ℕ) (F : ℕ → Finset ℕ) :=
  ∀ e∈hijos x c, Lote a k (hijo x e) (F e)

def grupo (x c : ℕ) (F : ℕ → Finset ℕ) :=
  insert x ((hijos x c).biUnion F)

theorem combina (h : Nodo a x r s c) (hi : 2^s<2^(5*k)*3^r) (hf : familia a k x c F) :
    Lote a k x (grupo x c F) := by
  intro y hy
  rcases mem_insert.mp hy with rfl|hp
  · exact ⟨⟨_,_,_,h,hi⟩,0,Sobre.cero ..⟩
  obtain ⟨e,he,hy⟩ := mem_biUnion.mp hp
  obtain ⟨hu,i,hv⟩ := hf e he _ hy
  exact ⟨hu,i+1,hv.trans (paso h he).2⟩

theorem aparte (h : Nodo a x r s c) (hf : familia a k x c F) :
    (↑(hijos x c) : Set ℕ).PairwiseDisjoint F := by
  intro e he j hj hne
  apply disjoint_left.mpr
  intro y hy hz
  obtain ⟨_,p,hp⟩ := hf e he _ hy
  obtain ⟨_,q,hq⟩ := hf j hj _ hz
  have he' := hp.trans (paso h he).1.primera
  have hj' := hq.trans (paso h hj).1.primera
  have ht := he'.unica hj'
  rw [show p=q by omega] at hp
  exact hne (distingue he hj (hp.llega.symm.trans hq.llega) h.impar.pos)

theorem sin_raiz (h : Nodo a x r s c) (hf : familia a k x c F) :
    x∉(hijos x c).biUnion F := by
  intro hx
  obtain ⟨e,he,hy⟩ := mem_biUnion.mp hx
  obtain ⟨_,p,hp⟩ := hf e he _ hy
  have := h.primera.unica (hp.trans (paso h he).1.primera)
  omega

theorem total (h : Nodo a x r s c) (hf : familia a k x c F) :
    #(grupo x c F)=(∑ e∈hijos x c, #(F e))+1 := by
  rw [grupo,card_insert_of_notMem (sin_raiz h hf),card_biUnion (aparte h hf)]

#print axioms combina
#print axioms aparte
#print axioms sin_raiz
#print axioms total
end
end Rapidez
