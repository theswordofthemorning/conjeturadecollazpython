/- Magnitudes de T sobre los enteros negativos y una palabra inicial de unos. -/
import LeyComun
namespace PrefijoImpar
open TresUnos PlazoQuinto

def paso (n : Nat) := if n%2 = 0 then n/2 else (3*n-1)/2
def fin : Nat → Nat → Nat
  | 0, n => n
  | j+1, n => fin j (paso n)
def pares : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, n => pares j (paso n) + (if n%2 = 0 then 1 else 0)

theorem magnitud (n t : Nat) : n ≤ 2^(pares t n)*fin t n := by
  induction t generalizing n with
  | zero => simp [pares, fin]
  | succ t ih =>
    have a := ih (paso n)
    rw [pares, fin]
    split
    · rw [Nat.pow_succ', Nat.mul_assoc]
      have : paso n = n/2 := by simp [paso, *]
      omega
    · have : paso n = (3*n-1)/2 := by simp [paso, *]
      rw [Nat.add_zero]
      omega

theorem inicial (d : Nat) : 2^(3*d) ≤ 9^d := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) d

theorem lejos {n d t : Nat} (a : 4*n = 3*9^d+1) (b : pares t n < 3*d) :
    1 < fin t n := by
  have c := inicial d
  have m := magnitud n t
  have p := Nat.pow_le_pow_right (n:=2) (by decide) (show pares t n + 1 ≤ 3*d by omega)
  rw [Nat.pow_succ] at p
  apply Nat.lt_of_not_ge
  intro h
  have := Nat.mul_le_mul_left (2^pares t n) h
  omega

theorem primero : pares 20 7 = 7 ∧ fin 20 7 = 5 := by decide +kernel

theorem probabilidad : 3^5*5*2 + 3^2*5^5 < 5^5*5*2 := by decide

theorem margen {x y d t j : Nat}
    (a : 1000*(2*d + peso t y) + 79*t < 1000*peso t x)
    (b : t ≤ j) (c : 20*j ≤ 21*t) :
    2*d + peso j y < peso j x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le b
  have := limites y t u
  have := limites x t u
  omega

theorem potencias : (3:Nat)^622 < 2^990 ∧ (3:Nat)^1999 > 2^3000 ∧
    (3:Nat)^5 < 2^8 ∧ (3:Nat)^40 > 2^63 := by decide +kernel

#print axioms magnitud
#print axioms inicial
#print axioms lejos
#print axioms primero
#print axioms probabilidad
#print axioms margen
#print axioms potencias
end PrefijoImpar
