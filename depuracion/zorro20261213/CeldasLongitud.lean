/- Discrepancia de un intervalo en una clase de residuos.
   Se cuentan n=r+P*j con A≤B*n<D. -/
import ComponenteLocal
namespace CeldasLongitud
variable {P r A B D c d v a b x y z : Nat}

def Corte (P r A B c : Nat) :=
  A≤B*(r+P*c) ∧ ∀ j, j<c → B*(r+P*j)<A

theorem prefijo (s : r<P) (q : Corte P r A B c) :
    B*P*c≤A+B*P ∧ A≤B*P*c+B*P := by
  have e := Nat.mul_le_mul_left B (Nat.le_of_lt s)
  have w := q.1
  rw [Nat.mul_add,← Nat.mul_assoc] at w
  constructor
  · cases c with
    | zero => simp
    | succ c =>
      have u := q.2 c (Nat.lt_succ_self _)
      rw [Nat.mul_add,← Nat.mul_assoc] at u
      rw [Nat.mul_succ]
      omega
  omega

theorem intervalo (s : r<P) (p : Corte P r A B c) (q : Corte P r D B d)
    (g : d=c+v) :
    B*P*v+A≤D+2*(B*P) ∧ D≤B*P*v+A+2*(B*P) := by
  have u := prefijo s p
  have w := prefijo s q
  rw [g,Nat.mul_add] at w
  omega

theorem borde (g : 0<a) (p : a*x≤b+D) (q : b≤a*y+D) :
    x≤y+2*D := by
  have u := Nat.mul_le_mul_right (2*D) g
  rw [Nat.one_mul] at u
  apply Nat.le_of_mul_le_mul_left _ g
  rw [Nat.mul_add]
  omega

theorem residuo (g : 0<D) (u : D*y+b=a*x+c)
    (w : D*z+b=a*(x+D*P*v)+c) : z%P=y%P := by
  have e : a*(D*P*v)=D*(P*(a*v)) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm a D,Nat.mul_left_comm a P]
  rw [Nat.mul_add,e] at w
  have t : z=y+P*(a*v) := by
    apply Nat.eq_of_mul_eq_mul_left g
    rw [Nat.mul_add]
    omega
  rw [t,Nat.add_mul_mod_self_left]

end CeldasLongitud
#print axioms CeldasLongitud.prefijo
#print axioms CeldasLongitud.intervalo
#print axioms CeldasLongitud.borde
#print axioms CeldasLongitud.residuo
