import CodexBAvocetasUnBloqueDecide

/- Codex B · R730 · Avocetas. A los diecinueve pasos, cada unidad ternaria se alcanza desde una V de índice positivo con un solo impar. En cuatro pasos se añade otro impar desde una unidad. -/
namespace CodexBAvocetasUnImparEnDiecinueve
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)

def indice (r : ℕ) := [0,9708,18204,0,38684,48540,0,67356,77596,0,97052,106780,
  0,126217,135926,0,155344,165052,0,182044,194180,0,213596,223004,0,242716,247580][r]?.getD 0
def raiz (r : ℕ) := [0,4,8,0,20,26,0,37,40][r]?.getD 0

set_option maxHeartbeats 1800000 in
theorem tabla : ∀ r<27, r%3≠0 → 0 < indice r ∧ iterar 19 (V (indice r))=r ∧
    peso 19 (V (indice r))=1 := by decide +kernel

theorem cuatro : ∀ r<9, r%3≠0 → raiz r%3≠0 ∧ iterar 4 (raiz r)=r ∧
    peso 4 (raiz r)=1 := by decide +kernel

attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {y : ℕ}

theorem primero (h : y%3≠0) : ∃ i, 0 < i ∧ Trazo 19 1 (V i) y := by
  have l : (y%27)%3≠0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣27)]
  obtain ⟨a,b,c⟩ := tabla _ (Nat.mod_lt y (by decide)) l
  refine ⟨indice (y%27)+2^18*(y/27),by omega,?_⟩
  have e : V (indice (y%27)+2^18*(y/27))=V (indice (y%27))+2^19*(9*(y/27)) := by
    unfold V CodexBTodasLasClasesEnCadaLinea.linea
    ring
  obtain ⟨t,w⟩ := alzar 19 (V (indice (y%27))) (9*(y/27))
  rw [e]
  refine ⟨t.trans ?_,w.trans c⟩
  rw [b,c,pow_one,←mul_assoc]
  exact Nat.mod_add_div _ 27

theorem otro (h : y%3≠0) : ∃ x, x%3≠0 ∧ Trazo 4 1 x y := by
  have l : (y%9)%3≠0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣9)]
  obtain ⟨a,b,c⟩ := cuatro _ (Nat.mod_lt y (by decide)) l
  obtain ⟨t,w⟩ := alzar 4 (raiz (y%9)) (3*(y/9))
  refine ⟨_,?_,t.trans ?_,w.trans c⟩
  · norm_num
    omega
  rw [b,c,pow_one,←mul_assoc]
  exact Nat.mod_add_div _ 9

end CodexBAvocetasUnImparEnDiecinueve
#print axioms CodexBAvocetasUnImparEnDiecinueve.tabla
#print axioms CodexBAvocetasUnImparEnDiecinueve.cuatro
#print axioms CodexBAvocetasUnImparEnDiecinueve.primero
#print axioms CodexBAvocetasUnImparEnDiecinueve.otro
