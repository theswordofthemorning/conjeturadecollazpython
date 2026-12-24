import CodexBAvocetasUnImparEnDiecinueve

/- Codex B · R731 · Avocetas. Una entrada de peso positivo se instala en todas las fechas a partir de 4w+15. La desigualdad del extremo derecho basta para que el índice quepa. -/
namespace CodexBAvocetasCuatroPorImpar
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasUnImparEnDiecinueve (primero otro)
open CodexBAvocetasInstalarUnDestino (ancho)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {w i j y g : ℕ}

theorem ceros (k y : ℕ) : Trazo k 0 (2^k*y) y := by
  induction k with
  | zero => simp [Trazo,iterar,peso]
  | succ k ih =>
    have a : T (2* (2^k*y))=2^k*y := by unfold T;split <;> omega
    rw [Trazo,pow_succ',mul_assoc,iterar,peso,a,ih.1,ih.2]
    omega

theorem unidad (u : y%3≠0) (k : ℕ) : (2^k*y)%3≠0 := by
  induction k with
  | zero => simpa using u
  | succ k ih => rw [pow_succ',mul_assoc];omega

theorem positivo (u : y%3≠0) (h : 0<w) (t : 4*w+15≤j) :
    ∃ i, 0 < i ∧ Trazo j w (V i) y := by
  induction w generalizing j y with
  | zero => omega
  | succ w ih =>
    cases w with
    | zero =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 19≤j by omega)
      obtain ⟨i,l,a⟩ := primero (unidad u k)
      exact ⟨i,l,junta (w:=1) (v:=0) a (ceros k y)⟩
    | succ w =>
      obtain ⟨x,l,a⟩ := otro u
      obtain ⟨i,b,c⟩ := ih l (by omega) (show 4*(w+1)+15≤j-4 by omega)
      exact ⟨i,b,by simpa only [Nat.sub_add_cancel (show 4≤j by omega)] using junta c a⟩

theorem cabe (e : Trazo j w (V i) y) (c : y<ancho g w) : i<2^(j+g) := by
  have a := BasesPadres.cota j (V i)
  rw [e.1,e.2] at a
  have b := a.trans_lt (Nat.mul_lt_mul_of_pos_left c (by positivity))
  rw [ancho,←mul_assoc,←mul_assoc,←pow_add,mul_comm _ (3^w)] at b
  have := (Nat.mul_lt_mul_left (by positivity : 0<3^w)).mp b
  unfold V CodexBTodasLasClasesEnCadaLinea.linea at this
  omega

end CodexBAvocetasCuatroPorImpar
#print axioms CodexBAvocetasCuatroPorImpar.ceros
#print axioms CodexBAvocetasCuatroPorImpar.unidad
#print axioms CodexBAvocetasCuatroPorImpar.positivo
#print axioms CodexBAvocetasCuatroPorImpar.cabe
