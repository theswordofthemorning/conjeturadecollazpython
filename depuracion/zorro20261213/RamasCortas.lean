/- Cada división en tres conserva el mismo cociente. Desde cinco
   impares iniciales basta la raíz del árbol. -/
import CruceCorto
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
attribute [local irreducible] iterar peso T

theorem cruceCorrecto {s E i a n j m k g r t : Nat}
    (c : cruzaCorto s E i a k g r=true) (l : k+g≤11)
    (u : j≤peso j m+(E+6))
    (b : 2^j*3^(12+s+(3*E+i))≤3^(peso j m)*2^(16+s+(4*E+i+1)))
    (p : 11≤peso 16 n) (f : iterar 16 n+1=2^s*(r+3^g*t))
    (x : 2^(4*E+i+1)*11*iterar j m+2^(4*E+i+1)*(3*marca i+11*(3-a))=
      3^(3*E+i+1)*(11*(3^s*(r+3^g*t))+27)) : False := by
  induction k generalizing g r t with
  | zero => simp [cruzaCorto] at c
  | succ k ih =>
    rw [cruzaCorto] at c
    simp only [Bool.or_eq_true,Bool.and_eq_true] at c
    rcases c with (c|c)|⟨⟨c0,c1⟩,c2⟩
    · exact descartaCaso c u b x
    · exact descartaOrigen p (by omega) f c
    have eq : r+3^g*t=r+t%3*3^g+3^(g+1)*(t/3) := by
      conv => lhs; rhs; rhs; rw [←Nat.mod_add_div t 3]
      rw [Nat.mul_add (3^g),←Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc (3^g) 3,Nat.mul_comm _ (t%3)]
    rw [eq] at x f
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with v|v|v
    · rw [v,Nat.zero_mul,Nat.add_zero] at x f
      exact ih c0 (by omega) f x
    · rw [v,Nat.one_mul] at x f
      exact ih c1 (by omega) f x
    · rw [v] at x f
      exact ih c2 (by omega) f x

theorem cortoCorrecto {s E i a n j m q : Nat}
    (c : cubreCorto (min s 5) E i a=true)
    (u : j≤peso j m+(E+6))
    (b : 2^j*3^(12+min s 5+(3*E+i))≤3^(peso j m)*2^(16+min s 5+(4*E+i+1)))
    (p : 11≤peso 16 n) (f : iterar 16 n+1=2^s*q)
    (x : 2^(4*E+i+1)*11*iterar j m+2^(4*E+i+1)*(3*marca i+11*(3-a))=
      3^(3*E+i+1)*(11*(3^s*q)+27)) : False := by
  unfold cubreCorto at c
  split at c
  · rename_i h
    rw [h] at b
    apply descartaCaso (t:=3^(s-5)*q) c u b
    rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,←Nat.mul_assoc (3^5),←Nat.pow_add,
        Nat.add_sub_of_le (by omega : 5≤s)]
    exact x
  · rw [Nat.min_eq_left (by omega : s≤5)] at c b
    apply cruceCorrecto (n:=n) (t:=q) c (by decide) u b p
    · simpa using f
    · simpa using x

#print axioms cruceCorrecto
#print axioms cortoCorrecto
end RamaImpar
