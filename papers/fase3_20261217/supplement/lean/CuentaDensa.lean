/- Una barrera en un extremo retiene al menos la proporción
   (3w-2n)/n de las palabras de peso w. -/
import ProductoPalabras
namespace CuentaDensa
open BinomioExcursion
variable {n w A B C D : Nat}

def buenas : Nat → Nat → Nat
  | 0,w => elegir 0 w
  | _+1,0 => 0
  | n+1,w+1 => if 2*(n+1)≤3*(w+1) then buenas n w+buenas n (w+1) else 0

theorem combinacion (g : 0<n) (t : (w+1)*B+w*A=n*A)
    (a : 3*w*A≤n*C+2*n*A) (b : 3*(w+1)*B≤n*D+2*n*B) :
    3*(w+1)*(A+B)≤(n+1)*(C+D)+2*(n+1)*(A+B) := by
  have u := Nat.mul_le_mul_left (n+1) a
  have v := Nat.mul_le_mul_left (n+1) b
  apply Nat.le_of_mul_le_mul_left _ g
  grind

theorem proporcion (n w : Nat) :
    3*w*elegir n w≤n*buenas n w+2*n*elegir n w := by
  induction n generalizing w with
  | zero => cases w <;> simp [elegir]
  | succ n ih =>
    cases w with
    | zero => simp
    | succ w =>
      rw [buenas,elegir]
      split
      · by_cases g : n=0
        · subst n
          cases w with
          | zero => decide
          | succ w => simp [elegir,buenas]
        exact combinacion (by omega) (relacion n w) (ih w) (ih (w+1))
      rename_i a
      exact Nat.le_add_left_of_le (Nat.mul_le_mul_right _ (by omega))

theorem cuarto (p : 0<n) (g : 3*n≤4*w) : elegir n w≤4*buenas n w := by
  have a := proporcion n w
  have u := Nat.mul_le_mul_right (elegir n w) g
  apply Nat.le_of_mul_le_mul_left _ p
  grind

end CuentaDensa
#print axioms CuentaDensa.combinacion
#print axioms CuentaDensa.proporcion
#print axioms CuentaDensa.cuarto
