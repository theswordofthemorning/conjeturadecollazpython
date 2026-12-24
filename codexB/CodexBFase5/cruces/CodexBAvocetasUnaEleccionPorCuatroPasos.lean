import CodexBAvocetasDosRamasPorOchoPasos

/- Codex B · R841 · Avocetas. El árbol admite todas las elecciones de k bloques de cuatro con un impar entre t bloques. Un margen inicial absorbe cualquier peso adicional v+1. -/
namespace CodexBAvocetasUnaEleccionPorCuatroPasos
open Finset
open Salidas (iterar T)
open Reinicios (peso)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasCuatroPorImpar (ceros unidad positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo
variable {j t w v y k : ℕ}

open CodexBAvocetasUnImparEnDiecinueve (otro)
open CodexBAvocetasDosRamasPorOchoPasos (par impar)

theorem pascal (u : y%3≠0) (l : 4*t+4*v+18≤j) (k : ℕ) :
    t.choose k ≤ cuenta j (v+1+k) y := by
  induction t generalizing k j y with
  | zero =>
    cases k with
    | zero =>
      obtain ⟨i,_,t⟩ := positivo u (show 0<v+1 by omega) (j:=j+1) (by omega)
      exact card_pos.mpr ⟨i,(primero ..).mpr t⟩
    | succ k => simp
  | succ t ih =>
    rw [←Nat.sub_add_cancel (show 4≤j by omega)]
    cases k with
    | zero =>
      simpa using (ih (j:=j-4) (unidad u 4) (by omega) 0).trans (par ..)
    | succ k =>
      obtain ⟨x,p,b⟩ := otro u
      rw [Nat.choose_succ_succ]
      apply le_trans _ (impar b (j-4) (v+1+k))
      exact Nat.add_le_add (ih p (by omega) k) (ih (unidad u 4) (by omega) (k+1))

theorem centro (t : ℕ) : 2^t≤(t+1)*t.choose (t/2) := by
  rw [←Nat.sum_range_choose]
  simpa only [card_range,smul_eq_mul] using
    sum_le_card_nsmul (range (t+1)) (Nat.choose t) _ (fun k _=>Nat.choose_le_middle k t)

end CodexBAvocetasUnaEleccionPorCuatroPasos
#print axioms CodexBAvocetasUnaEleccionPorCuatroPasos.pascal
#print axioms CodexBAvocetasUnaEleccionPorCuatroPasos.centro
