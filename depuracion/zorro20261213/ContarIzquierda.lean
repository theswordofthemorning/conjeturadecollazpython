/- Recuento de los restos binarios que carecen de una marca de visita. -/
import VisitaIzquierda
namespace ExactaIzquierda

def libres : Nat → Nat → Nat → List Nat
  | 0,n,r => if buena n r then [] else [r]
  | d+1,n,r => if buena n r then [] else libres d (n+1) r ++ libres d (n+1) (r+2^n)

def total : Nat → Nat → Nat → Nat
  | 0,n,r => if buena n r then 0 else 1
  | d+1,n,r => if buena n r then 0 else total d (n+1) r + total d (n+1) (r+2^n)

theorem longitud (d n r : Nat) : (libres d n r).length=total d n r := by
  induction d generalizing n r with
  | zero => simp only [libres,total]; split <;> rfl
  | succ d ih =>
    simp only [libres,total]
    split
    · rfl
    rw [List.length_append,ih,ih]

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem cantidad : total 20 0 0=5385 := by decide +kernel
#print axioms cantidad
end ExactaIzquierda
