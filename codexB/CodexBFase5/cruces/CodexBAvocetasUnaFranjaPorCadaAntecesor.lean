import CodexBAvocetasUnaEleccionPorCuatroPasos
import CodexBAvocetasHuecosAcotadosEntreLosPesos

/- Codex B · R842 · Avocetas. De cada origen de la fibra se obtiene un tramo en la progresión. A tiempo H, todos los puntos del tramo devuelven el origen que lo produjo. -/
namespace CodexBAvocetasUnaFranjaPorCadaAntecesor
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

def Tramo (a m L H s d z i : ℕ) :=
  0 < i ∧ i+L<2^d ∧ ∀ k≤L, Trazo H s (a+m*(i+k)) (base z)

theorem distribuye (p : 0<m) (a L : ℕ) :
    ∃ H s, ∀ j v y, y<3^(s+v) → ∀ z∈grupo j v y,
      ∃ i, Tramo a m L H s (H+j) z i := by
  obtain ⟨s,H,h⟩ := acceso (a+m*(L+1))
  refine ⟨H,s,fun j v y l z e=>?_⟩
  obtain ⟨r,_,f⟩ := h (base z) (by unfold base;omega)
  have t := junta (f _ le_rfl).1 ((miembro ..).mp e)
  obtain ⟨i,u,k,c⟩ := recorta p (cabe t l)
  refine ⟨i,u,k,fun n b=>?_⟩
  obtain ⟨g,r',w⟩ := c n b
  rw [w]
  exact (f g r').1

theorem separados {z z' : ℕ} (h : Tramo a m L H s d z b)
    (g : Tramo a m L H s d z' c) (e : z≠z') : b+L<c ∨ c+L<b := by
  by_contra z0
  have u := (h.2.2 (c-b) (by omega)).1
  have v := (g.2.2 (b-c) (by omega)).1
  rw [show b+(c-b)=c+(b-c) by omega] at u
  have q := u.symm.trans v
  unfold base at q
  omega

end CodexBAvocetasUnaFranjaPorCadaAntecesor
#print axioms CodexBAvocetasUnaFranjaPorCadaAntecesor.distribuye
#print axioms CodexBAvocetasUnaFranjaPorCadaAntecesor.separados
