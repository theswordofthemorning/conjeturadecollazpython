import CodexBAvocetasUnaMasEnDieciocho

/- Codex B · R751 · Avocetas. Diferencias finitas enteras. La recurrencia del último paso y la vuelta del destino se conservan a cada orden. -/
namespace CodexBAvocetasDiferenciasDeUnConteo
open Finset
open CodexBAvocetasCuentaDeUnaFibra (cuenta)
open CodexBAvocetasDosSumandos (dos)
open CodexBAvocetasPeriodoDeUnDestino (periodo giro)
open CodexBAvocetasUnaMasEnDieciocho (vueltas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def delta (P : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0,j => f j
  | k+1,j => delta P f k (j+P) - delta P f k j

def dif (P k w j y : ℕ) := delta P (fun t=>cuenta t w y) k j
def factor (x : ℕ) (A : ℤ) : ℤ := if x%3=0 then 0 else A

theorem siguiente (P k w j y : ℕ) :
    dif P (k+1) w j y=dif P k w (j+P) y-dif P k w j y := by
  rw [dif,delta]
  rfl

theorem recurre (P k w j y : ℕ) :
    dif P k (w+1) (j+1) y=dif P k (w+1) j (2*y)+
      if y%3=2 then dif P k w j ((2*y-1)/3) else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [dif,delta,dos,Nat.cast_add]
    split <;> simp
  | succ k ih =>
    rw [siguiente,siguiente,siguiente,add_right_comm j,ih,ih]
    split <;> ring

theorem vuelve {w W : ℕ} (l : w≤W) (k j y : ℕ) :
    dif (periodo W) k w j (2^periodo W*y)=dif (periodo W) k w j y := by
  unfold dif
  rw [show (fun t=>(cuenta t w (2^periodo W*y):ℤ))=(fun t=>(cuenta t w y:ℤ))
      by funext t;rw [giro l]]

theorem arranca (W j y : ℕ) :
    dif (periodo (W+1)) 1 1 j y=factor y (3^W) := by
  have h : periodo (W+1)=18*3^W := by unfold periodo;ring
  simp only [h,dif,delta,vueltas,factor]
  split <;> simp

theorem suma {α : Type} (S : Finset α) (F : α → ℕ → ℤ) (P k j : ℕ) :
    delta P (fun t=>∑ a ∈ S,F a t) k j=∑ a ∈ S,delta P (F a) k j := by
  induction k generalizing j with
  | zero => simp [delta]
  | succ k ih => simp only [delta,ih,sum_sub_distrib]

end CodexBAvocetasDiferenciasDeUnConteo
#print axioms CodexBAvocetasDiferenciasDeUnConteo.siguiente
#print axioms CodexBAvocetasDiferenciasDeUnConteo.recurre
#print axioms CodexBAvocetasDiferenciasDeUnConteo.vuelve
#print axioms CodexBAvocetasDiferenciasDeUnConteo.arranca
#print axioms CodexBAvocetasDiferenciasDeUnConteo.suma
