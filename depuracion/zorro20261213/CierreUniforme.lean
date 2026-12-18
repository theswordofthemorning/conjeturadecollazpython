/- Dos tramos del argumento de cierre. La cuenta de pares y el
   segundo momento global pertenecen a la prueba escrita. -/
import Reinicios
namespace CierreUniforme
open Salidas Reinicios

theorem par {M N q : Nat} (g : 0<q) (a : q*q ≤ N) (b : N ≤ M) :
    (q*N+2*M)*(N+q) ≤ q*N*N+5*M*N := by
  have l : q ≤ N := Nat.le_trans (by simpa using Nat.mul_le_mul_left q g) a
  have t := Nat.mul_le_mul_right N (Nat.le_trans a b)
  have u := Nat.mul_le_mul_left M l
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add (2*M),Nat.mul_assoc q N q,
    Nat.mul_comm N q,Nat.mul_assoc 2 M N,Nat.mul_assoc 2 M q,Nat.mul_assoc 5 M N]
  rw [Nat.mul_assoc q q N] at t
  omega

theorem suficiente (R : Nat) : (3^R)^2 ≤ 2^(4*R) := by
  rw [← Nat.pow_mul, Nat.mul_comm R 2, Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem escoger (B d R a j : Nat) :
    iterar R (B+d*(a+2^R*j)) =
      iterar R (B+d*a) + (d*3^(peso R (B+d*a)))*j := by
  rw [Nat.mul_add,← Nat.add_assoc, Nat.mul_left_comm d (2^R),
    (alzar R (B+d*a) (d*j)).1, Nat.mul_left_comm _ d, Nat.mul_assoc]

theorem cabe {R k a j : Nat} (u : a < 2^R) (v : j < 2^k) :
    a+2^R*j < 2^(R+k) := by
  have := Nat.mul_le_mul_left (2^R) v
  rw [Nat.mul_succ] at this
  rw [Nat.pow_add]
  omega

#print axioms par
#print axioms suficiente
#print axioms escoger
#print axioms cabe
end CierreUniforme
