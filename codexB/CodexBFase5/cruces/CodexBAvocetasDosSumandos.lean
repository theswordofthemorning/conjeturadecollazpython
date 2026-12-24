import CodexBAvocetasCuentaDeUnaFibra

/- Codex B · R739 · Avocetas. Recurrencia exacta por la última paridad, con un sumando de peso menor y sin restas en el conteo. -/
namespace CodexBAvocetasDosSumandos
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open Finset
open CodexBAvocetasCuentaDeUnaFibra
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

theorem paso (j w y i : ℕ) :
    i∈grupo (j+1) w y ↔
      T (iterar j (base i))=y ∧ peso j (base i)+iterar j (base i)%2=w := by
  rw [miembro,Trazo,Salidas.sumar,Cota.sumaPeso,iterar,peso,iterar,peso,add_zero]

theorem nada (j y : ℕ) : cuenta (j+1) 0 y=cuenta j 0 (2*y) := by
  have a : grupo (j+1) 0 y=grupo j 0 (2*y) := by
    ext i
    rw [paso,miembro,Trazo,T]
    split <;> omega
  rw [cuenta,cuenta,a]

theorem dos (j w y : ℕ) :
    cuenta (j+1) (w+1) y=cuenta j (w+1) (2*y)+
      if y%3=2 then cuenta j w ((2*y-1)/3) else 0 := by
  split
  next e =>
    have a : grupo (j+1) (w+1) y=grupo j (w+1) (2*y) ∪ grupo j w ((2*y-1)/3) := by
      ext i
      rw [paso,mem_union,miembro,miembro,Trazo,Trazo,T]
      split <;> omega
    rw [cuenta,a,card_union_of_disjoint (disjuntos (by omega))]
    rfl
  next e =>
    have a : grupo (j+1) (w+1) y=grupo j (w+1) (2*y) := by
      ext i
      rw [paso,miembro,Trazo,T]
      split <;> omega
    rw [cuenta,cuenta,a,add_zero]

theorem ceros (j y : ℕ) : cuenta j 0 y=if (2^j*y)%9=4 then 1 else 0 := by
  induction j generalizing y with
  | zero => simp [inicial]
  | succ j ih => rw [nada,ih,pow_succ,mul_assoc]

end CodexBAvocetasDosSumandos
#print axioms CodexBAvocetasDosSumandos.paso
#print axioms CodexBAvocetasDosSumandos.nada
#print axioms CodexBAvocetasDosSumandos.dos
#print axioms CodexBAvocetasDosSumandos.ceros
