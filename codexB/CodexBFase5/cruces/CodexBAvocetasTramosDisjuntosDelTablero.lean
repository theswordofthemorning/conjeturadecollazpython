import CodexBAvocetasUnaFranjaPorCadaAntecesor

/- Codex B · R843 · Avocetas. Los inicios contados provienen de tramos disjuntos, incluso si la progresión devuelve los puntos en otro orden. -/
namespace CodexBAvocetasTramosDisjuntosDelTablero
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasCuatroPorImpar (ceros unidad positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo
variable {j t w v y k : ℕ}

open CodexBElMismoMargenParaBloquesEnteros (Lote acceso)
open CodexBUnaFranjaParaTodosLosPrefijos (cabe)
open CodexBDosPrefijosEnCualquierProgresion (recorta)
variable {a m L s H d i b c : ℕ}

open CodexBAvocetasUnaFranjaPorCadaAntecesor (Tramo distribuye separados)
variable {N M : ℕ} {P Q : ℕ → Prop}

def Tramos (d L N : ℕ) (P : ℕ → Prop) :=
  ∃ U : Finset ℕ, N≤U.card ∧
    (∀ i∈U, 0 < i ∧ i+L<2^d ∧ ∀ k≤L, P (i+k)) ∧
    ∀ i∈U, ∀ j∈U, i≠j → i+L<j ∨ j+L < i

theorem debilita (h : Tramos d L N P) (l : M≤N) (g : ∀ k, P k → Q k) :
    Tramos d L M Q := by
  obtain ⟨U,v,c,f⟩ := h
  exact ⟨U,l.trans v,fun i u=>⟨(c i u).1,(c i u).2.1,fun k t=>g _ ((c i u).2.2 k t)⟩,f⟩

theorem recoge (h : ∀ z∈grupo j v y, ∃ i, Tramo a m L H s d z i)
    (g : ∀ z∈grupo j v y, ∀ i, Tramo a m L H s d z i → ∀ k≤L, P (i+k)) :
    Tramos d L (cuenta j v y) P := by
  choose! f t using h
  have inj : Set.InjOn f (grupo j v y) := by
    intro z u b c e
    by_contra r
    have q := separados (t z u) (t b c) r
    omega
  refine ⟨(grupo j v y).image f,by rw [card_image_of_injOn inj];exact le_rfl,?_,?_⟩
  · intro i p
    obtain ⟨z,u,rfl⟩ := mem_image.mp p
    exact ⟨(t z u).1,(t z u).2.1,g z u _ (t z u)⟩
  intro i p r b e
  obtain ⟨z,u,rfl⟩ := mem_image.mp p
  obtain ⟨c,a,rfl⟩ := mem_image.mp b
  exact separados (t z u) (t c a) (fun l=>e (congrArg f l))

end CodexBAvocetasTramosDisjuntosDelTablero
#print axioms CodexBAvocetasTramosDisjuntosDelTablero.debilita
#print axioms CodexBAvocetasTramosDisjuntosDelTablero.recoge
