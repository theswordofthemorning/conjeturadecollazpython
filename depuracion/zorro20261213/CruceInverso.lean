/- Tritonas. Masa del primer cruce en el árbol de antecesores.
   El numerador se mide sobre 3^n. El par conserva el peso y el
   impar lo divide por tres. Se detiene al alcanzar a/b ≤ 3. -/
import Std
namespace Tritonas.Cruce

def masa : Nat → Nat → Nat → Nat
  | 0,a,b => if a≤3*b then 1 else 0
  | n+1,a,b => if a≤3*b then 3^(n+1)
    else 3*masa n (2*a) b + masa n (2*a-b) (3*b)

theorem frontera {a b : Nat} (h : a≤3*b) : (2*a+5*b)^2≤121*b^2 := by
  have e := Nat.pow_le_pow_left (show 2*a+5*b≤11*b by omega) 2
  rw [Nat.mul_pow] at e
  exact e

theorem polinomio {a b : Nat} (h : 3*b≤a) :
    (2*a+5*b)^2*((4*a+13*b)^2+3*(4*a+5*b)^2) ≤ (4*a+5*b)^2*(4*a+13*b)^2 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (2*(3*b+u)+5*b)^2*((4*(3*b+u)+13*b)^2+3*(4*(3*b+u)+5*b)^2)
      + (93*b^4+3584*u*b^3+1360*u^2*b^2+128*u^3*b) =
      (4*(3*b+u)+5*b)^2*(4*(3*b+u)+13*b)^2 := by grind
  rw [←e]
  exact Nat.le_add_right _ _

theorem combina {x y p l r t : Nat} (hl : 0<l) (hr : 0<r)
    (a : x*l≤p) (b : y*r≤9*p) (c : t*(r+3*l)≤l*r) :
    (3*x+y)*t≤3*p := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hl hr)
  calc
    (3*x+y)*t*(l*r) = (3*(x*l)*r+(y*r)*l)*t := by grind
    _ ≤ (3*p*r+9*p*l)*t := Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a))
        (Nat.mul_le_mul_right _ b))
    _ = 3*p*(t*(r+3*l)) := by grind
    _ ≤ 3*p*(l*r) := Nat.mul_le_mul_left _ c

theorem controla (n a b : Nat) (hb : 0<b) :
    masa n a b*(2*a+5*b)^2≤3^n*(121*b^2) := by
  induction n generalizing a b with
  | zero =>
    rw [masa]
    split
    · rename_i h
      simpa using frontera h
    simp
  | succ n ih =>
    rw [masa]
    split
    · rename_i h
      exact Nat.mul_le_mul_left _ (frontera h)
    rename_i h
    have e := ih (2*a) b hb
    have f := ih (2*a-b) (3*b) (by omega)
    rw [show 2*(2*a)+5*b=4*a+5*b by omega] at e
    rw [show 2*(2*a-b)+5*(3*b)=4*a+13*b by omega,
      show 3^n*(121*(3*b)^2)=9*(3^n*(121*b^2)) by grind] at f
    rw [show 3^(n+1)=3*3^n by rw [Nat.pow_succ'],Nat.mul_assoc]
    exact combina (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      e f (polinomio (by omega))

theorem inicial (n w : Nat) (hw : 0<w) :
    masa n (2*w-1) 3*(4*w+13)^2 ≤ 3^n*1089 := by
  have h := controla n (2*w-1) 3 (by decide)
  rw [show 2*(2*w-1)+5*3=4*w+13 by omega] at h
  exact h

#print axioms polinomio
#print axioms combina
#print axioms controla
#print axioms inicial
end Tritonas.Cruce
