import CodexBContarRectas
import CodexBBarrera27

/- Codex B · Dos recuentos que incluyen la raíz del árbol. -/
namespace CodexBCuenta27
open CodexBRectas CodexBBarrera27 CodexBContarRectas CodexBPrimerExceso
def zona (p : ℕ) := {z | Sale (p-1) z p}
def original : Recta := ⟨4616,0⟩
def otra : Recta := ⟨cumbre.base+cumbre.paso,cumbre.paso⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2000

theorem cero : (zona 4616).ncard=1171 :=
  contar (b:=pred original) (y:=original) (d:=78) (by decide +kernel) (by decide) 0

theorem positivas (t : ℕ) : (zona (valor cumbre (t+1))).ncard=1130 := by
  have q : valor cumbre (t+1)=valor otra t := by
    simp only [valor,otra,Nat.mul_succ];omega
  rw [q]
  have s := anterior (x:=otra) (by decide) t
  have k : valor otra t-1=valor (pred otra) t := by omega
  unfold zona
  rw [k]
  exact contar (b:=pred otra) (y:=otra) (d:=78) (by decide +kernel) (by decide) t

end CodexBCuenta27

#print axioms CodexBCuenta27.cero
#print axioms CodexBCuenta27.positivas
