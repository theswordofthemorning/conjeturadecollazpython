/- Entrada por 8 y vuelta por 2. El parámetro a compensa la pendiente
   de las r vueltas. El coste del acceso es a+2r+6. -/
import EntradaOchenta
import CosteAcceso

namespace EntradaOcho
open Salidas Copa FalloMenor TresUnos

theorem izquierda {a l v : Nat} (p : 27*l+7=2^(a+4)*v) :
    iterar (a+4) (9*l+2)=v := by
  rw [show a+4=1+(a+3) by omega, Nat.pow_add,Nat.mul_assoc] at p
  rw [show a+4=1+(a+3) by omega,sumar,show iterar 1 (9*l+2)=2^(a+3)*v
    from paso _ (by omega),dobles]

theorem derecha {a r l v t : Nat} (p : 27*l+7=2^(a+4)*v)
    (q : 3^(a+3)*v=1+2^(2+2*r)*t) :
    iterar (a+2*r+6) (81*l+20)=9*(3^r*t)+2 := by
  have e : 81*l+20+1=2^(a+4)*(3*v) := by rw [Nat.mul_left_comm]; omega
  have u := Triangulo.racha _ _ _ e
  rw [Nat.mul_left_comm (3^(a+4)),Nat.pow_succ' (n:=a+3),Nat.mul_assoc,q] at u
  have z : iterar (a+4) (81*l+20)=8+2^(2+2*r)*(9*t) := by
    rw [Nat.mul_left_comm (2^(2+2*r))]
    omega
  have w := EntradaOchenta.ocho r
  rw [show a+2*r+6=a+4+(2+2*r) by omega,sumar,z,trasladar,w.1,w.2,
      Nat.mul_left_comm (3^r),Nat.add_comm 2]

theorem margen {a r v t : Nat} (s : 2^(a+2*r)≤3^(a+r))
    (q : 3^(a+3)*v=1+2^(2+2*r)*t) : 27*(2^a*v)≤4*(3^r*t)+1 := by
  have d := Nat.mul_le_mul_right v s
  rw [Nat.add_comm a, Nat.pow_add 2, Nat.add_comm a, Nat.pow_add 3,
      Nat.mul_assoc,Nat.mul_assoc] at d
  have g := congrArg (fun z => 3^r*z) q
  change 3^r*(3^(a+3)*v)=3^r*(1+2^(2+2*r)*t) at g
  rw [Nat.add_comm a 3,Nat.pow_add 3 3,Nat.mul_assoc (3^3),Nat.mul_left_comm (3^r) (3^3),
      Nat.mul_add,Nat.mul_one,Nat.pow_add 2 2,Nat.mul_assoc (2^2),
      Nat.mul_left_comm (3^r) (2^2),Nat.mul_left_comm (3^r) (2^(2*r))] at g
  have h : 3^r≤2^(2*r) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2*r) (by decide : 0<2))
  rw [Nat.mul_left_comm (2^(2*r)) 27,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^(2*r)) 4]
  omega

theorem condiciones {a r l v t : Nat} (s : 2^(a+2*r)≤3^(a+r))
    (p : 27*l+7=2^(a+4)*v) (q : 3^(a+3)*v=1+2^(2+2*r)*t) :
    l<3^r*t ∧ 0<v ∧ 12*(v+1)≤9*(3^r*t)+2 := by
  have g := margen s q
  rw [Nat.add_comm a 4,Nat.pow_add,Nat.mul_assoc] at p
  have d := Nat.mul_le_mul_right v (Nat.pow_pos (a:=2) (n:=a) (by decide))
  rw [Nat.one_mul] at d
  have h : 0<v := by
    cases v with
    | zero => rw [Nat.mul_zero] at p; omega
    | succ => omega
  omega

theorem raiz {a r l v t : Nat} (s : 2^(a+2*r)≤3^(a+r))
    (p : 27*l+7=2^(a+4)*v) (q : 3^(a+3)*v=1+2^(2+2*r)*t)
    (h : Antes (9*(3^r*t)+2)) : Llega (9*(3^r*t)+2) := by
  have d := condiciones s p q
  apply ConsultasCortas.raiz h d.1 (derecha p q)
  exact ⟨a+4,by rw [izquierda p]; exact d.2⟩

theorem enlace {a r l v t : Nat} (s : 2^(a+2*r)≤3^(a+r))
    (p : 27*l+7=2^(a+4)*v) (q : 3^(a+3)*v=1+2^(2+2*r)*t)
    (h : Antes (9*(3^r*t)+2)) (b : Bajo (9*(3^r*t)+2) (81*(3^r*t)+20)) :
    Bien (3^r*t) := ConsultasCortas.enlace h (raiz s p q h) b

#print axioms izquierda
#print axioms derecha
#print axioms margen
#print axioms condiciones
#print axioms raiz
#print axioms enlace
end EntradaOcho
