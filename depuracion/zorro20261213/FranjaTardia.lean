/- Descartar los posibles orígenes al volver desde s=54p+13.
   u/v es la pendiente de la palabra inversa y a su valor en 13. -/
namespace FranjaTardia

variable {A a u v p L : Nat}

theorem derecho (g : 0<p) (t : 81*v*L ≤ 81*v*p+p)
    (v3 : v%2=1) (h : A*v=54*p*u+a*v) (w : A < 81*L)
    (c : a%81=20) (f : (a+1)*v ≤ 14*u) : False := by
  have i := Nat.mul_le_mul_right v (show 21 ≤ a+1 by omega)
  have b := Nat.mul_le_mul_left (27*p) (show 3*v+1 ≤ 2*u by omega)
  have d := Nat.mul_lt_mul_of_pos_right w (show 0<v by omega)
  grind

theorem izquierdo (g : 0<p) (t : 81*v*L ≤ 81*v*p+p)
    (v3 : 0<v) (h : A*v=54*p*u+a*v) (w : A < 9*L)
    (c : a%9=2) (f : (a+1)*v ≤ 14*u) : False := by
  have i := Nat.mul_le_mul_right v (show 3 ≤ a+1 by omega)
  have b := Nat.mul_le_mul_left (27*p) (show 3*v ≤ 14*u by omega)
  have d := Nat.mul_lt_mul_of_pos_right w v3
  have j := Nat.mul_le_mul_right p v3
  grind

theorem grande (t : 81*L ≤ 82*p)
    (w : A < 81*L) (a : 486*p ≤ 4*A) : False := by omega

theorem coincide (p A : Nat) (h : 2*(A+1)=3*(54*p+14)) :
    A=81*p+20 := by omega

theorem presupuesto (j n H : Nat) (a : j≤H) (b : n < 14+2*j) :
    n+j+4 ≤ 3*H+18 := by omega

#print axioms derecho
#print axioms izquierdo
#print axioms grande
#print axioms coincide
#print axioms presupuesto
end FranjaTardia
