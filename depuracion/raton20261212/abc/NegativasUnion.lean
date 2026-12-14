/- Dos referencias no positivas. Se permiten referencias no periódicas,
   longitudes cero y un hueco con paridad libre. -/
import DosTramosABC
import BaseNegativa
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro CambiosFantasma OAI.NumberTheory.ABC
open PuenteFases (referencia)
variable {x n m a b g : ℕ} {δ : ℝ}

theorem testigo (hx : 0<x) (hs : Sigue n x a) :
    ∃ u : ℕ, 0<u ∧ 2^n*u=x+a ∧ 3^peso n x*u=iterar n x+referencia n a := by
  have hc := (show Nat.Coprime 2 3 by decide).pow n (peso n x)
  obtain ⟨u,hu⟩ := hc.dvd_of_dvd_mul_left ⟨_,bloque hs⟩
  have he := bloque hs
  rw [hu,mul_left_comm] at he
  exact ⟨u,Nat.pos_of_mul_pos_left (by rw [←hu]; omega : 0<2^n*u),hu.symm,
    Nat.mul_left_cancel (by positivity) he⟩

def salto (x n a g b : ℕ) : ℤ :=
  let y := iterar n x
  aditivo g y+2^g*b-3^peso g y*referencia n a

theorem trasladar (hx : 0<x) (ha : Sigue n x a)
    (hb : Sigue m (iterar g (iterar n x)) b) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ 2^n*u=x+a ∧
      Suma (3^(peso n x+peso g (iterar n x))*u) (2^(g+m)*v) (salto x n a g b).natAbs := by
  obtain ⟨u,hu,hu',hey⟩ := testigo hx ha
  obtain ⟨v,hv,hv',_⟩ := testigo (iterado_positivo (iterado_positivo hx _) _) hb
  refine ⟨u,v,hu,hv,hu',?_⟩
  let A := 3^(peso n x+peso g (iterar n x))*u
  let B := 2^(g+m)*v
  have he : (B:ℤ)-A=salto x n a g b := by
    unfold B A salto aditivo
    rw [pow_add,mul_assoc,hv',pow_add,mul_comm (3^peso n x),mul_assoc,hey]
    push_cast
    ring
  have hh := signos (A:ℤ) (B:ℤ)
  rw [←neg_sub,he,Int.natAbs_neg] at hh
  exact hh

theorem negativas (hABC : Conjecture) (he : 0<δ) :
    ∃ K : ℝ, 1≤K ∧ ∀ x n a g m b : ℕ, 0<x → Sigue n x a →
      Sigue m (iterar g (iterar n x)) b →
      (2:ℝ)^((1-δ)*↑(n+(g+m):ℕ)) ≤ K*↑(x+a:ℕ)*↑(max 1 (salto x n a g b).natAbs) := by
  obtain ⟨M,hm,hp⟩ := hABC (δ/16) (by positivity)
  refine ⟨max 1 (6*M),le_max_left _ _,?_⟩
  intro x n a g m b hx ha hb
  obtain ⟨u,v,hu,hv,hx',hs⟩ := trasladar hx ha hb
  rw [←hx']
  exact potencia hs rfl (by have := longitud_peso n x; have := longitud_peso g (iterar n x); omega)
    hu hv he hp hm (le_max_left _ _) (le_max_right _ _)

theorem sin_hueco (x n a b : ℕ) :
    salto x n a 0 b=(b:ℤ)-referencia n a := by
  simp [salto,aditivo,iterar,peso]

#print axioms testigo
#print axioms trasladar
#print axioms negativas
#print axioms sin_hueco
end Camaleonas.Uniones
