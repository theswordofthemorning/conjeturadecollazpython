/- Cola uniforme de V bajo pesos 1 y 3. El umbral racional a/b
   se actualiza al leer el primer bit de la palabra. -/
import EventoMaximo
namespace ColaAditiva
variable {a b x y t : Nat}

def peso : Nat → Nat → Nat → Nat
  | 0,a,_ => if a=0 then 1 else 0
  | h+1,a,b => peso h a (2*b)+3*peso h (3*a-b) (2*b)

theorem total (h a b : Nat) : peso h a b≤4^h := by
  induction h generalizing a b with
  | zero => rw [peso]; split <;> decide
  | succ h ih =>
    rw [peso,Nat.pow_succ]
    have := ih a (2*b)
    have := ih (3*a-b) (2*b)
    omega

theorem mezcla (p : 0<b) (g : 3*b≤a)
    (u : (a+2*b)*x≤8*b*t) (v : (3*a+b)*y≤8*b*t) :
    (a+b)*(x+3*y)≤16*b*t := by
  have c := Nat.mul_le_mul_left (3*a+b) u
  have d := Nat.mul_le_mul_left (3*(a+2*b)) v
  have e := Nat.mul_le_mul_left (a+b) (Nat.add_le_add c d)
  have z := Nat.mul_le_mul_left (8*b*b*t) g
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0<a+2*b) (by omega : 0<3*a+b))
  grind

theorem cola (h a b : Nat) (p : 0<b) : (a+b)*peso h a b≤4*b*4^h := by
  induction h generalizing a b with
  | zero => rw [peso]; split <;> simp <;> omega
  | succ h ih =>
    by_cases g : 3*b≤a
    · have u := ih a (2*b) (by omega)
      have v := ih (3*a-b) (2*b) (by omega)
      rw [show 3*a-b+2*b=3*a+b by omega] at v
      rw [show 4*(2*b)=8*b by omega] at u v
      rw [peso,Nat.pow_succ,show 4*b*(4^h*4)=16*b*4^h by grind]
      exact mezcla p g u v
    exact Nat.mul_le_mul (by omega) (total _ _ _)

end ColaAditiva
#print axioms ColaAditiva.mezcla
#print axioms ColaAditiva.cola
