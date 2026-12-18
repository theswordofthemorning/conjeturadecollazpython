/- Encuentro de dos paridades de peso distinto. Cada lista se lee
   cronológicamente. Los parámetros actúan sobre z+1. -/
namespace FechaRed

def datos : List Nat → Nat × Nat × Nat
  | [] => (1,0,1)
  | b::l =>
    let (f,q,d) := datos l
    if b=0 then (f, f+2*q, 2*d) else (3*f, 2*q, 2*d)

def der : List Nat := [0,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,1]
def izq : List Nat := [0,1,1,1,1,0,1,0,0,1,0,1,0,0,1,1,0,0]

theorem palabras : datos der=(3^5,393411,2^18) ∧ datos izq=(3^9,393411,2^18) ∧
    datos (der ++ [1,0,1])=(3^7,5113563,2^21) ∧
    datos (der.take 17)=(3^4,131137,2^17) := by decide +kernel

theorem encuentro (y z u v : Nat) (s : y+1=81*(z+1))
    (g : 2^18*(u+1)=3^5*(y+1)+393411)
    (h : 2^18*(v+1)=3^9*(z+1)+393411) : u=v := by omega

theorem codigo (p q : Nat) (r : 0<p) (k : 16*(9*q+3)=81*p+21)
    (m : (81*p+21)%128=0) :
    q%9=6 ∧ q%8=5 ∧ p%8=3 ∧ 16*q+3=9*p ∧ q<p := by omega

theorem comun (a r z : Nat) (u : z=16*r+3)
    (e : 2*(9*r+2)=3*a+1) :
    a=6*r+1 ∧ (z/2)%4=1 ∧ (3*(z/2)+1)/4=a := by omega

theorem hojas (a b : Nat) (g : a%27=22) (e : 9*b+5=8*a) :
    (2*a+1)%9=0 ∧ (2*a+1)%27≠0 ∧ 9*(b+1)=4*(2*a+1) := by omega

theorem recuento (h d Q : Nat) (t : 200000≤h) (u : 5*d≤h)
    (k : 7*Q≤17*d+20) : 200*(d+18)+317*Q+6*h+200≤200*h := by omega

#print axioms palabras
#print axioms encuentro
#print axioms codigo
#print axioms comun
#print axioms hojas
#print axioms recuento
end FechaRed
