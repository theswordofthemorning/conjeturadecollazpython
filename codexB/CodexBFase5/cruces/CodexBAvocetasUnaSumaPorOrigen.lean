import CodexBAvocetasUnOrigenPorColumna

/- Codex B · R812 · Avocetas. Cualquier lista finita de orígenes válidos proporciona una suma sin duplicados en profundidades que ya admiten todos los anchos de la lista. -/
namespace CodexBAvocetasUnaSumaPorOrigen
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasLosTresOrigenes (Origen Tres)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta)
open CodexBAvocetasLaCuartaEnSetenta (X)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasUnOrigenPorColumna (ultima unica criterio)
open CodexBAvocetasCuentaDeUnaFibra (grupo cuenta primero)
open CodexBAvocetasVentanaSobreLaFila (rango posicion)
open CodexBAvocetasSeisConteosSeguidos (halladas)
open Finset

abbrev Firma := ℕ × ℕ × ℕ
def valida (a : Firma) := Origen a.1 a.2.1 a.2.2
def Clase (d : ℕ) (a : Firma) := grupo (d-a.1) a.2.1 a.2.2
def cuantas (d : ℕ) (S : Finset Firma) := (S.biUnion (Clase d)).card
def cabe (S : Finset Firma) (d : ℕ) := ∀ a ∈ S, valida a ∧ a.1≤d

variable {d i : ℕ} {a : Firma} {S : Finset Firma}

theorem identifica (e : valida a) (t : a.1≤d) (g : i∈Clase d a) :
    i<2^d ∧ ultima d i (d-a.1+1) := by
  obtain ⟨y,w⟩ := (primero ..).mp g
  have h := posicion (d-a.1) i
  constructor
  · have u := (rango (d-a.1) i a.1).mpr (by
      rw [←h.1,←h.2,w,y]
      exact e.1.2.2.1)
    rwa [Nat.sub_add_cancel t] at u
  refine ⟨by omega,?_⟩
  rw [w,y,show d+1-(d-a.1+1)=a.1 by omega]
  exact e

theorem distintas (h : cabe S d) : (S : Set Firma).PairwiseDisjoint (Clase d) := by
  intro a t b u v
  apply disjoint_left.mpr
  intro i r s
  obtain ⟨A,B⟩ := h a t
  obtain ⟨C,D⟩ := h b u
  obtain ⟨e,l⟩ := identifica A B r
  have f := unica e l (identifica C D s).2
  have z : a.1=b.1 := by omega
  obtain ⟨y,w⟩ := (primero ..).mp r
  obtain ⟨j,k⟩ := (primero ..).mp s
  rw [z] at y w
  exact v (Prod.ext z (Prod.ext (w.symm.trans k) (y.symm.trans j)))

theorem suma (h : cabe S d) : cuantas d S=∑ a ∈ S,cuenta (d-a.1) a.2.1 a.2.2 := by
  rw [cuantas,card_biUnion (distintas h)]
  rfl

open CodexBAvocetasCertificado (lectura)

local instance (d i : ℕ) : Decidable (Empareja d i) := by
  unfold Empareja CodexBAvocetasUnSoloEmparejamientoLocal.Dos CodexBAvocetasUnSoloEmparejamientoLocal.Par
  simp only [←lectura]
  infer_instance

theorem reales {j : ℕ} (h : cabe S (j+2)) : S.biUnion (Clase (j+2)) ⊆ halladas j := by
  intro i a
  obtain ⟨b,t,g⟩ := mem_biUnion.mp a
  obtain ⟨u,f⟩ := identifica (h b t).1 (h b t).2 g
  rw [halladas,mem_filter,mem_range]
  exact ⟨u,(criterio u).mpr ⟨_,f⟩⟩

end CodexBAvocetasUnaSumaPorOrigen
#print axioms CodexBAvocetasUnaSumaPorOrigen.identifica
#print axioms CodexBAvocetasUnaSumaPorOrigen.distintas
#print axioms CodexBAvocetasUnaSumaPorOrigen.suma
#print axioms CodexBAvocetasUnaSumaPorOrigen.reales
