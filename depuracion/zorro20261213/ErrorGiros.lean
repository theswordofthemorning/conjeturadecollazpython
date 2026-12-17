/- Error de aproximación al giro sin términos aditivos, sin divisiones.
   a/b es la posición ideal y c el precio de activación. -/
import GiroDerecho
namespace ErrorGiros
variable {a b c x y j : Nat}

def Cerca (a b c x j : Nat) :=
  b*x≤a*c+2*(j+1)*a ∧ a*c≤b*x+2*(j+1)*a

theorem izquierda (n : Nat) : Cerca 2 3 (24*n+17) (16*n+11) 0 := by
  unfold Cerca
  omega

theorem derecha (n : Nat) : Cerca 3 4 (24*n+17) (18*n+13) 0 := by
  unfold Cerca
  omega

theorem inversaD (p : Cerca a b c x j) (l : b≤2*a) (e : 3*y+1=4*x) :
    Cerca (4*a) (3*b) c y (j+1) := by
  have f := congrArg (fun u => b*u) e
  unfold Cerca at *
  grind

theorem inversaR (p : Cerca a b c x j) (l : b≤2*a) (e : 3*y+1=2*x) :
    Cerca (2*a) (3*b) c y (j+1) := by
  have f := congrArg (fun u => b*u) e
  unfold Cerca at *
  grind

theorem directaD (p : Cerca a b c x j) (l : b≤2*a) (e : 4*y=3*x+1) :
    Cerca (3*a) (4*b) c y (j+1) := by
  have f := congrArg (fun u => b*u) e
  unfold Cerca at *
  grind

theorem doble (p : Cerca a b c x j) (l : b≤2*a) (e : 8*y=9*x+5) :
    Cerca (9*a) (8*b) c y (j+1) := by
  have f := congrArg (fun u => b*u) e
  unfold Cerca at *
  grind

end ErrorGiros
#print axioms ErrorGiros.izquierda
#print axioms ErrorGiros.derecha
#print axioms ErrorGiros.inversaD
#print axioms ErrorGiros.inversaR
#print axioms ErrorGiros.directaD
#print axioms ErrorGiros.doble
