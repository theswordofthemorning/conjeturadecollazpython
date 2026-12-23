import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/- Elementary definitions and identities extracted from the laboratory
   so that this proof has no dependency on the meeting-time archive. -/

namespace Salidas
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def iterar : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iterar n (T x)


theorem abrir (k n : Nat) : iterar (k+1) n = iterar k (T n) := rfl

theorem sumar (a b n : Nat) : iterar (a+b) n = iterar b (iterar a n) := by
  induction a generalizing n with
  | zero => simp [iterar]
  | succ a ih => rw [Nat.succ_add, iterar, abrir a, ih]


end Salidas

namespace Reinicios
open Salidas

def peso : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => x%2 + peso k (T x)


theorem bit (x k b : Nat) :
    (x+2^(k+1)*b)%2=x%2 ∧
    T (x+2^(k+1)*b) = T x + 2^k*(3^(x%2)*b) := by
  rw [Nat.pow_succ',Nat.mul_assoc]
  have e : (x+2*(2^k*b))%2=x%2 := by omega
  refine ⟨e,?_⟩
  unfold T
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h,Nat.pow_zero,Nat.one_mul]
    simp only [if_true]
    omega
  · rw [h,Nat.pow_one,←Nat.mul_assoc (2^k), Nat.mul_comm (2^k) 3, Nat.mul_assoc 3]
    simp only [Nat.one_ne_zero, if_false]
    omega

theorem alzar (k x b : Nat) :
    iterar k (x+2^k*b)=iterar k x+3^peso k x*b ∧
    peso k (x+2^k*b)=peso k x := by
  induction k generalizing x b with
  | zero => simp [iterar,peso]
  | succ k ih =>
    obtain ⟨hi, hp⟩ := ih (T x) (3^(x%2)*b)
    rw [iterar, iterar, peso, peso, (bit x k b).1, (bit x k b).2,hi,hp,
        Nat.pow_add,Nat.mul_comm (3^(x%2)) (3^peso k (T x)),Nat.mul_assoc]
    exact ⟨rfl,rfl⟩


end Reinicios

namespace Cota
open Salidas Reinicios

theorem sumaPeso (a b x : Nat) :
    peso (a+b) x = peso a x + peso b (iterar a x) := by
  induction a generalizing x with
  | zero => simp [peso,iterar]
  | succ a ih => rw [Nat.succ_add, peso, ih, peso, iterar, Nat.add_assoc]


end Cota

namespace BasesPadres
open Salidas

theorem positivo (i r : Nat) (h : 0 < r) : 0 < iterar i r := by
  induction i generalizing r with
  | zero => exact h
  | succ i ih =>
    rw [iterar]
    apply ih
    unfold T
    split <;> omega


end BasesPadres

namespace CodexBVisita
open Salidas

theorem paso (x i : ℕ) : iterar (i+1) x = T (iterar i x) :=
  sumar i 1 x


end CodexBVisita

#print axioms Salidas.sumar
#print axioms Reinicios.alzar
#print axioms Cota.sumaPeso
#print axioms BasesPadres.positivo
#print axioms CodexBVisita.paso
