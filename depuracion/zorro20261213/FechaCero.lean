/- Inversión desde las dos posibles hojas de la clase 3 módulo 8.
   (a*p+b)/d representa el valor más uno. Tras P el padre es par. -/
namespace FechaCero

def revisar : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, a, _, d, _ => decide (162*d ≤ a)
  | n+1, a, b, d, par =>
    if 162*d ≤ a then true else
    decide (9 ∣ a ∧ d ≤ b ∧ d%3 ≠ 0) &&
    decide (b%9 ≠ (3*d)%9 ∨ (a=81*d ∧ b=21*d)) &&
    revisar n (2*a) (2*b-d) d true &&
    revisar n (2*a) (2*b) d false &&
    (par || revisar n (3*a) (3*b) (2*d) false) &&
    (decide (b%3 ≠ (2*d)%3) || revisar n (4*a/3) ((4*b-2*d)/3) d false)

theorem arbol : revisar 7 27 7 1 false = true ∧
    revisar 7 54 14 1 false = true := by decide +kernel

theorem indices (a : Nat) :
    143+288*a < 509+1024*a ∧ (143+288*a)%8=7 ∧ (509+1024*a)%8=5 ∧
    725+1458*a>509+1024*a ∧ (725+1458*a)%9≠2 ∧
    3*(725+1458*a)=2175+4374*a ∧
    3*(2175+4374*a+1)=2*(3264+6561*a) := by omega

theorem encuentro (a : Nat) (h : a%8=0) :
    let x := 81*(509+1024*a)+20
    let y := 81*(143+288*a)+20
    let D := fun n : Nat => (3*n+1)/4
    let u := D (D x)
    let v := D (u/2)
    let t := 2175+4374*a
    x%4=1 ∧ D x%4=1 ∧ u%16=3 ∧ u/2%4=1 ∧ v%8=5 ∧
    v/2%2=0 ∧ v/2/2=t ∧ y%16=3 ∧ y/2%4=1 ∧ D (y/2)=2*t+1 := by
  dsimp
  omega

theorem presupuesto (h c l J r : Nat) (tam : 1000000*(1+c)≤h)
    (centro : l+28=h*5/24+c+(h*5/24+c+999)/1000)
    (j : J=(171*(l+28)+49)/50) (t : r=h-(12+l+J)) :
    r+12+l+J=h ∧ 4794*l ≤ 1000*(h-10) ∧ 370*l≤1000*r ∧ 25000≤l := by omega

#print axioms arbol
#print axioms indices
#print axioms encuentro
#print axioms presupuesto
end FechaCero
