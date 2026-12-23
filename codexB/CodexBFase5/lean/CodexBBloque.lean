import CodexBDesfase
import CodexBFaseComun

/- Codex B · Una sola traslación de un intervalo entero.
   Se puede fijar cualquier prefijo binario de su primera entrada. -/
namespace CodexBBloque
open Salidas Reinicios CodexBMismoPaso CodexBDesfase
variable {x y d e L i J : ℕ}

theorem libre (x y J : ℕ) : ∃ d t, J≤d ∧ Igual d (x+2^J*t) (y+2^J*t) := by
  have no (z : ℕ) : 0<peso J z → iterar J z%3≠0 :=
    fun h=>CodexBFaseComun.no_tres ⟨rfl,rfl⟩ h
  obtain ⟨d,t,a,b⟩ := cualquier (no x) (no y)
  obtain ⟨mx,nx⟩ := alzar J x t
  obtain ⟨my,ny⟩ := alzar J y t
  refine ⟨J+d,t,by omega,?_,?_⟩
  · rw [sumar,sumar,mx,my]
    exact a
  rw [Cota.sumaPeso,Cota.sumaPeso,mx,my,nx,ny]
  exact b

def Bloque (d x L : ℕ) := ∀ i≤L, Igual d x (x+i)

theorem prolonga (h : Bloque d x L) (p : d≤e) (t : ℕ) :
    Bloque e (x+2^d*t) L := by
  intro i l
  rw [add_right_comm x _ i]
  exact despues (mueve (h i l) t) p

theorem coloca (x J L : ℕ) : ∃ d t, J≤d ∧ Bloque d (x+2^J*t) L := by
  induction L with
  | zero =>
    exact ⟨J,0,le_rfl,fun i a=>by rw [show i=0 by omega,add_zero];exact refl _ _⟩
  | succ L ih =>
    obtain ⟨d,t,p,h⟩ := ih
    obtain ⟨e,b,q,g⟩ := libre (x+2^J*t) (x+2^J*t+(L+1)) d
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨e,t+2^k*b,by omega,?_⟩
    rw [show x+2^J*(t+2^k*b)=x+2^J*t+2^(J+k)*b by ring]
    intro i l
    rcases l.eq_or_lt with a|a
    · rw [a,add_right_comm (x+2^J*t) _ (L+1)]
      exact g
    exact prolonga h q b _ (by omega)

theorem todas (x J L : ℕ) : ∃ d t, J≤d ∧
    ∀ b, Bloque d (x+2^J*t+2^d*b) L := by
  obtain ⟨d,t,p,h⟩ := coloca x J L
  exact ⟨d,t,p,prolonga h le_rfl⟩

end CodexBBloque

#print axioms CodexBBloque.libre
#print axioms CodexBBloque.coloca
#print axioms CodexBBloque.todas

