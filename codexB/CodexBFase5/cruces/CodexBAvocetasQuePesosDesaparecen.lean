import CodexBAvocetasLaDiferenciaSuperior

/- Codex B · R754 · Avocetas. Las diferencias de orden mayor que el peso se anulan. Al orden del máximo peso sólo queda la última capa de la lista. -/
namespace CodexBAvocetasQuePesosDesaparecen
open CodexBAvocetasPeriodoDeUnDestino (periodo giro)
open CodexBAvocetasDiferenciasDeUnConteo
open CodexBAvocetasCadaPesoEsUnCuasipolinomio (solo)
open CodexBAvocetasLaDiferenciaSuperior (superior exacta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {w W k : ℕ}

theorem primera (l : w≤W) (j y : ℕ) : dif (periodo W) (w+1) w j y=0 := by
  rw [siguiente]
  cases w with
  | zero =>
    simp only [dif,delta,solo _ (periodo W),giro l,sub_self]
  | succ w =>
    cases W with
    | zero => omega
    | succ W => rw [superior (by omega),superior (by omega),sub_self]

theorem anula (l : w≤W) (e : w<k) (j y : ℕ) : dif (periodo W) k w j y=0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|b
    · exact primera l j y
    rw [siguiente,ih b,ih b,sub_zero]

theorem capa (l : w≤W+1) (j y : ℕ) (t : y%3≠0) :
    dif (periodo (W+1)) (W+1) w j y=if w=W+1 then (periodo (W+1):ℤ)^W else 0 := by
  split
  next h => rw [h];exact exacta W j y t
  next h => exact anula l (by omega) j y

end CodexBAvocetasQuePesosDesaparecen
#print axioms CodexBAvocetasQuePesosDesaparecen.primera
#print axioms CodexBAvocetasQuePesosDesaparecen.anula
#print axioms CodexBAvocetasQuePesosDesaparecen.capa
