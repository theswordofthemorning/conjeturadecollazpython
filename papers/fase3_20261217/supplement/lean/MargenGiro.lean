/- Una comparación distinta de la rotación exige precio pequeño
   respecto del denominador de la posición. -/
import ErrorGiros
namespace MargenGiro
open ErrorGiros
variable {a b c x j X : Nat}

theorem izquierda (p : Cerca a b c x j) (l : a≤b) (u : 4*a≠3*b)
    (g : 10*(j+1)*b<c) : (4*x+2≤3*c ↔ 4*a<3*b) := by
  have t := Nat.mul_le_mul_left (2*(j+1)) l
  unfold Cerca at p
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro k
    have r := Nat.mul_le_mul_right c (show 3*b+1≤4*a by omega)
    have f := Nat.mul_le_mul_left b h
    grind
  intro h
  have r := Nat.mul_le_mul_right c (show 4*a+1≤3*b by omega)
  apply Nat.le_of_not_lt
  intro z
  have f := Nat.mul_le_mul_left b (Nat.le_of_lt z)
  grind

theorem derecha (p : Cerca a b c x j) (l : a≤b) (u : 3*a≠2*b)
    (g : 9*(j+1)*b<c) : (3*x+3≤2*c ↔ 3*a<2*b) := by
  have t := Nat.mul_le_mul_left (2*(j+1)) l
  unfold Cerca at p
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro k
    have r := Nat.mul_le_mul_right c (show 2*b+1≤3*a by omega)
    have f := Nat.mul_le_mul_left b h
    grind
  intro h
  have r := Nat.mul_le_mul_right c (show 3*a+1≤2*b by omega)
  apply Nat.le_of_not_lt
  intro z
  have f := Nat.mul_le_mul_left b (Nat.le_of_lt z)
  grind

theorem umbral (p : Cerca a b c x j)
    (g : ¬(X<x ↔ b*X<a*c)) :
    (a*c≤b*X+2*(j+1)*a ∧ b*X≤a*c+2*(j+1)*a) := by
  unfold Cerca at p
  rcases Nat.lt_or_ge X x with e|e
  · have t := Nat.mul_le_mul_left b (Nat.le_of_lt e)
    omega
  have t := Nat.mul_le_mul_left b e
  omega

end MargenGiro
#print axioms MargenGiro.izquierda
#print axioms MargenGiro.derecha
#print axioms MargenGiro.umbral
