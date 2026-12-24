import CodexBAvocetasUnaSumaPorOrigen

/- Codex B · R813 · Avocetas. Tres orígenes pequeños y nueve nacidos de X dan doce familias disjuntas. Queda una sola de peso cuatro. -/
namespace CodexBAvocetasLosDoceOrigenes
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

open CodexBAvocetasNueveOrigenesAdicionales (Nueve disponible)
open CodexBAvocetasLosTresOrigenes (conocidos)
open CodexBAvocetasUnaSumaPorOrigen (Firma valida Clase cuantas cabe distintas suma reales)

def doce : Finset Firma :=
  {(0,0,1),(1,0,4),(2,2,152),(65,3,X),(67,2,X),(69,1,X),(71,0,X),
   (66,4,X),(68,3,X),(70,2,X),(72,1,X),(74,0,X)}

theorem ficha (K w x : ℕ) :
    (K,w,x)∈doce ↔ Tres K w x ∨ (Nueve K w ∧ x=X) := by
  simp only [doce,mem_insert,mem_singleton,Prod.mk.injEq,Tres,Nueve]
  constructor
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    all_goals decide
  rintro ((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|⟨(⟨l,g⟩|⟨l,g⟩),rfl⟩)
  all_goals try decide
  all_goals interval_cases w <;> obtain rfl : K=_ := Nat.eq_sub_of_add_eq g <;> decide

theorem datos {a : Firma} (h : a∈doce) : valida a ∧ a.1≤74 ∧ a.2.1≤4 := by
  obtain ⟨K,w,x⟩ := a
  rw [ficha] at h
  rcases h with g|⟨n,rfl⟩
  · have t := CodexBAvocetasLosTresOrigenes.tres g
    exact ⟨t,by unfold Tres at g;dsimp;omega⟩
  obtain ⟨_,e,u⟩ := CodexBAvocetasNueveOrigenesAdicionales.rango n
  exact ⟨disponible n,e,u⟩

theorem unica_alta : (doce.filter fun a=>a.2.1=4).card=1 ∧ doce.card=12 := by
  decide +kernel

theorem lista {d : ℕ} (t : 74≤d) : cabe doce d :=
  fun _ h=>⟨(datos h).1,le_trans (datos h).2.1 t⟩

def total (j : ℕ) := cuantas (j+74) doce

theorem inferior (j : ℕ) : total j≤(halladas (j+72)).card := by
  rw [total,cuantas,show j+74=j+72+2 by omega]
  apply card_le_card
  exact reales (j:=j+72) (lista (by omega))

theorem formula (j : ℕ) :
    total j=∑ a ∈ doce, cuenta (j+(74-a.1)) a.2.1 a.2.2 := by
  rw [total,suma (lista (by omega))]
  apply sum_congr rfl
  intro a h
  have m := (datos h).2.1
  rw [show j+74-a.1=j+(74-a.1) by omega]

end CodexBAvocetasLosDoceOrigenes
#print axioms CodexBAvocetasLosDoceOrigenes.ficha
#print axioms CodexBAvocetasLosDoceOrigenes.datos
#print axioms CodexBAvocetasLosDoceOrigenes.unica_alta
#print axioms CodexBAvocetasLosDoceOrigenes.lista
#print axioms CodexBAvocetasLosDoceOrigenes.inferior
#print axioms CodexBAvocetasLosDoceOrigenes.formula
