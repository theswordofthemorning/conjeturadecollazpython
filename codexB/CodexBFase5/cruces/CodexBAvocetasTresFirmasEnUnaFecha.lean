import CodexBAvocetasOSiempreExcepciones

/- Codex B · R793 · Avocetas. Las tres familias se reconocen en una sola fecha d menos uno. Quedan dos destinos de peso cero y uno de peso dos. Todos los índices caben. -/
namespace CodexBAvocetasTresFirmasEnUnaFecha
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open Finset
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasLasTresFormasEnLaV (Formas)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBUnImparNoBasta (pares)
open CodexBAvocetasVentanaSobreLaFila (rango)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def tres (j : ℕ) := (grupo j 0 4 ∪ grupo j 0 8) ∪ grupo j 2 152

theorem par (j i y : ℕ) : i∈grupo j 0 y ↔ V i=2^(j+1)*y := by
  rw [primero]
  constructor
  · intro h
    have e := pares h.2
    rwa [h.1] at e
  intro e
  rw [e]
  exact ceros ..

theorem equiv (j i : ℕ) : i∈tres j ↔ Formas (j+2) i := by
  rw [tres,mem_union,mem_union,par,par,primero,Formas,
    show j+2+1=j+1+2 by omega,show j+2+2=j+1+3 by omega,show j+2-1=j+1 by omega,
    pow_add _ (j+1) 2,pow_add _ (j+1) 3,and_iff_right (by omega : 1≤j+2),or_assoc]
  rfl

theorem cabe {j w y i : ℕ} (h : i∈grupo j w y) (l : y<ancho 2 w) : i<2^(j+2) := by
  obtain ⟨a,b⟩ := (miembro ..).mp h
  rwa [rango,a,b]

theorem rango_tres {j i : ℕ} (h : i∈tres j) : i<2^(j+2) := by
  rw [tres,mem_union,mem_union] at h
  rcases h with (a|a)|a <;> exact cabe a (by decide)

theorem cuantos (j : ℕ) : (tres j).card=cuenta j 0 4+cuenta j 0 8+cuenta j 2 152 := by
  have e : Disjoint (grupo j 0 4) (grupo j 0 8) := by
    apply disjoint_left.mpr
    intro i u v
    have h := ((miembro ..).mp u).1.symm.trans ((miembro ..).mp v).1
    omega
  have f : Disjoint (grupo j 0 4 ∪ grupo j 0 8) (grupo j 2 152) :=
    disjoint_union_left.mpr ⟨disjuntos (by decide),disjuntos (by decide)⟩
  rw [tres,card_union_of_disjoint f,card_union_of_disjoint e]
  rfl

end CodexBAvocetasTresFirmasEnUnaFecha
#print axioms CodexBAvocetasTresFirmasEnUnaFecha.par
#print axioms CodexBAvocetasTresFirmasEnUnaFecha.equiv
#print axioms CodexBAvocetasTresFirmasEnUnaFecha.cabe
#print axioms CodexBAvocetasTresFirmasEnUnaFecha.rango_tres
#print axioms CodexBAvocetasTresFirmasEnUnaFecha.cuantos
