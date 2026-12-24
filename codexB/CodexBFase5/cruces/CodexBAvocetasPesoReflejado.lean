import CodexBAvocetasReflejo

/- Codex B · R679 · Avocetas. En los dos extremos coinciden los contadores de impares. Una vez que la distancia derecha llega a uno, suma un impar por paso. -/
namespace CodexBAvocetasPesoReflejado
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasReflejo (menos retro paso)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def cuenta : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => x%2+cuenta d (menos x)

variable {x y b d : ℕ}

theorem comun (e : x+y=2^d*b) : peso d x=cuenta d y := by
  induction d generalizing x y b with
  | zero => simp [peso,cuenta]
  | succ d ih =>
    rw [pow_succ',mul_assoc] at e
    obtain ⟨p,t⟩ := paso e
    rw [mul_left_comm] at t
    rw [peso,cuenta,ih t,p]

theorem sigue (e : retro d y=1) (n : ℕ) :
    retro (d+n) y=1 ∧ cuenta (d+n) y=cuenta d y+n := by
  induction d generalizing y with
  | zero =>
    rw [retro] at e
    subst y
    simp only [zero_add,cuenta]
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [retro,cuenta,show menos 1=1 by decide,ih.1,ih.2]
      exact ⟨rfl,by omega⟩
  | succ d ih =>
    rw [retro] at e
    rw [Nat.succ_add,retro,cuenta,cuenta,(ih e).1,(ih e).2]
    exact ⟨rfl,(Nat.add_assoc ..).symm⟩

end CodexBAvocetasPesoReflejado
#print axioms CodexBAvocetasPesoReflejado.comun
#print axioms CodexBAvocetasPesoReflejado.sigue
