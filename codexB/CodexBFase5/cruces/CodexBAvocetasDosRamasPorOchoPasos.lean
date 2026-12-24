import CodexBAvocetasConteoDeLasExcepciones

/- Codex B · R746 · Avocetas. Para cualquier unidad, se puede doblar el número de orígenes al conceder ocho pasos y un impar. La estimación es uniforme en el destino. -/
namespace CodexBAvocetasDosRamasPorOchoPasos
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open Finset
open CodexBAvocetasCuentaDeUnaFibra
open CodexBAvocetasUnImparEnDiecinueve (otro)
open CodexBAvocetasCuatroPorImpar (ceros unidad positivo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso grupo

variable {j w z y n : ℕ}

theorem par (j w n y : ℕ) : cuenta j w (2^n*y)≤cuenta (j+n) w y :=
  card_le_card (incluye (w:=w) (ceros n y))

theorem impar (t : Trazo 4 1 z y) (j w : ℕ) :
    cuenta j w z + cuenta j (w+1) (2^4*y)≤cuenta (j+4) (w+1) y := by
  rw [cuenta,cuenta,cuenta,←card_union_of_disjoint (disjuntos (by omega))]
  exact card_le_card (union_subset (incluye (j:=j) (w:=w) t) (incluye (j:=j) (w:=w+1) (ceros 4 y)))

theorem dos (a : ∀ z, z%3≠0 → n≤cuenta j w z) (u : y%3≠0) :
    2*n≤cuenta (j+8) (w+1) y := by
  obtain ⟨x,b,h⟩ := otro u
  obtain ⟨z,v,r⟩ := otro (unidad u 4)
  have f := (a _ (unidad b 4)).trans (par j w 4 x)
  have e := (a _ v).trans (Nat.le_add_right .. |>.trans (impar r j w))
  rw [two_mul]
  exact (Nat.add_le_add f e).trans (impar h (j+4) w)

theorem arbol (u : y%3≠0) (l : 8*w+18≤j) : 2^w≤cuenta j (w+1) y := by
  induction w generalizing j y with
  | zero =>
    obtain ⟨i,_,t⟩ := positivo u (by decide : 0<1) (j:=j+1) (by omega)
    exact card_pos.mpr ⟨i,(primero ..).mpr t⟩
  | succ w ih =>
    rw [pow_succ',←Nat.sub_add_cancel (show 8≤j by omega)]
    exact dos (fun z a=>ih a (by omega)) u

end CodexBAvocetasDosRamasPorOchoPasos
#print axioms CodexBAvocetasDosRamasPorOchoPasos.par
#print axioms CodexBAvocetasDosRamasPorOchoPasos.impar
#print axioms CodexBAvocetasDosRamasPorOchoPasos.dos
#print axioms CodexBAvocetasDosRamasPorOchoPasos.arbol
