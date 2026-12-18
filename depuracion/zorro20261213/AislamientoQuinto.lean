/- La proyección de un lector sobre 13 entra en una órbita pequeña.
   Sólo se usan naturales en los puntos que ya son enteros. -/
namespace AislamientoQuinto

def T (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

def visita (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => T (visita x i)

def pequeno (x : Nat) : Prop :=
  x=1 ∨ x=2 ∨ x=4 ∨ x=5 ∨ x=8 ∨ x=10

theorem queda {x : Nat} (e : pequeno x) : pequeno (T x) := by
  unfold pequeno T at *
  split <;> omega

theorem choque (x i : Nat) (h : x=20 ∨ x=2) (g : 11 ≤ visita x (i+1)) :
    False := by
  have a : pequeno (visita x (i+1)) := by
    clear g
    induction i with
    | zero => simp only [visita]; unfold pequeno T; split <;> omega
    | succ i ih => exact queda ih
  unfold pequeno at a
  omega

theorem etiqueta (x : Nat) (b : 0<x) (a : x+1 < 14*3) (c : x%81=20) :
    x=20 := by omega

theorem izquierda (x : Nat) (b : 0<x) (a : 3*(x+1)<14) (c : x%9=2) :
    x=2 := by omega

theorem borde (A p : Nat) (h : 4*(A+1)=9*(54*p+14))
    (w : A%9=2) : False := by omega

theorem soloLibre (a : Nat) (h : 9*a ≥ 9+12*16)
    (e : a=20 ∨ a=2) : False := by omega

theorem resto (n j E : Nat) (h : 7*n < 10*(j+3)) (b : j≤E) :
    n+j < (17*E+30)/7+1 := by omega

theorem potencias : 4^10*2^7 > 3^17 ∧ 3^200 < 2^317 ∧
    7*200*97 > 20*17*317 + 7*200*20 := by
  decide +kernel

theorem cantidad (h E q : Nat) (t : 100000 ≤ h) (r : 5*E ≤ h)
    (k : 7*q ≤ 17*E+37) :
    200*(E+4)+317*q+6*h+200 ≤ 200*h := by omega

#print axioms cantidad
#print axioms choque
#print axioms etiqueta
#print axioms izquierda
#print axioms borde
#print axioms soloLibre
#print axioms resto
#print axioms potencias
end AislamientoQuinto
