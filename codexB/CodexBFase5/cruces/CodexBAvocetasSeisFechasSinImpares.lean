import CodexBAvocetasCuatroPorImpar

/- Codex B · R732 · Avocetas. El peso cero se lee en una sola de seis fases, incluso si apareció originalmente en el índice cero. -/
namespace CodexBAvocetasSeisFechasSinImpares
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBUnImparNoBasta (pares)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def fase (j y : ℕ) := (2^(j%6)*y)%9=8

variable {i y j : ℕ}

theorem vuelta (j y : ℕ) : (2^(j+6)*y)%9=(2^j*y)%9 := by
  rw [pow_add,mul_right_comm]
  norm_num
  omega

theorem fase_iff (j y : ℕ) : fase j y ↔ (2^j*y)%9=8 := by
  unfold fase
  have t : ∀ r k : ℕ, (2^(r+6*k)*y)%9=(2^r*y)%9 := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←add_assoc,vuelta,ih]
  have a := t (j%6) (j/6)
  rw [Nat.mod_add_div] at a
  rw [a]

theorem necesaria (a : Trazo j 0 (V i) y) : fase j y := by
  have t := pares a.2
  rw [a.1] at t
  rw [fase_iff,←t,V,CodexBTodasLasClasesEnCadaLinea.linea]
  omega

theorem instala (a : fase j y) (l : 6≤j) : ∃ i, 0 < i ∧ Trazo j 0 (V i) y := by
  have h := (fase_iff j y).mp a
  have u : 1≤y := by
    by_contra! b
    rw [show y=0 by omega,mul_zero] at h
    omega
  have q : 64≤2^j*y := by
    simpa using Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) l) u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc] at h q
  refine ⟨(2^(6+k)*y)/18,?_,?_⟩
  · rw [pow_add,mul_assoc]
    omega
  have e : V (2^(6+k)*y/18)=2^(6+k)*y := by
    rw [V,CodexBTodasLasClasesEnCadaLinea.linea,pow_add,mul_assoc]
    norm_num at h q ⊢
    omega
  rw [e]
  exact ceros _ _

end CodexBAvocetasSeisFechasSinImpares
#print axioms CodexBAvocetasSeisFechasSinImpares.vuelta
#print axioms CodexBAvocetasSeisFechasSinImpares.fase_iff
#print axioms CodexBAvocetasSeisFechasSinImpares.necesaria
#print axioms CodexBAvocetasSeisFechasSinImpares.instala
