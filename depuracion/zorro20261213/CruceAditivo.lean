/- Un primer prefijo satisface simultáneamente dos desigualdades.
   El recuento exacto admite una cota sin factor de longitud. -/
import ColaAditiva
namespace CruceAditivo
open ColaAditiva
variable {h u v a b : Nat}

def arbol : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,u,v,a,_ => if u≤v ∧ a=0 then 1 else 0
  | h+1,u,v,a,b => if u≤v ∧ a=0 then 2^(h+1) else
      arbol h (2*u) v a (2*b)+arbol h (2*u) (3*v) (3*a-b) (2*b)

theorem masa (h b : Nat) : peso h 0 b=2^h*2^h := by
  induction h generalizing b with
  | zero => simp [peso]
  | succ h ih =>
    simp only [peso,Nat.mul_zero,Nat.zero_sub,ih,Nat.pow_succ]
    grind

theorem cambio (h u v a b : Nat) : u*2^h*arbol h u v a b≤v*peso h a b := by
  induction h generalizing u v a b with
  | zero =>
    rw [arbol,peso]
    by_cases g : u≤v ∧ a=0
    · simp [g.1,g.2]
    rw [if_neg g,Nat.mul_zero]
    omega
  | succ h ih =>
    rw [arbol]
    split
    · rename_i g
      rw [g.2,masa,Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ g.1
    have x := ih (2*u) v a (2*b)
    have y := ih (2*u) (3*v) (3*a-b) (2*b)
    rw [peso,Nat.pow_succ]
    grind

theorem cota (h u v a b : Nat) (p : 0<b) :
    (a+b)*u*arbol h u v a b≤4*b*v*2^h := by
  have g := Nat.mul_le_mul_left (a+b) (cambio h u v a b)
  have t := Nat.mul_le_mul_left v (cola h a b p)
  rw [show (4:Nat)=2*2 by decide,Nat.mul_pow] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=h) (by decide : 0<2))
  grind

end CruceAditivo
#print axioms CruceAditivo.masa
#print axioms CruceAditivo.cambio
#print axioms CruceAditivo.cota
