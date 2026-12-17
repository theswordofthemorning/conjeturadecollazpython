/- Parar en cualquier prefijo conserva la masa y el valor medio
   de 3A−2(B+1) bajo los pesos 1,3. Denominador común 8^h. -/
import SeparacionTernaria
namespace CompensaTernaria

abbrev Regla := Nat → Nat → Nat → Bool
abbrev Valor := Nat → Nat → Nat → Nat

def evaluar (p : Regla) (f : Valor) : Nat → Nat → Nat → Nat → Nat
  | 0,a,q,l => f a q l
  | h+1,a,q,l =>
    if p a q l then 8^(h+1)*f a q l
    else evaluar p f h a (2*q) (2*l)+3*evaluar p f h (3*a) (2*q+a) (2*l)

def masa : Valor := fun _ _ l => l
def triple : Valor := fun a _ _ => 3*a
def doble : Valor := fun _ q l => 2*(q+l)

theorem total (p : Regla) (h a q l : Nat) : evaluar p masa h a q l=8^h*l := by
  induction h generalizing a q l with
  | zero => simp [evaluar,masa]
  | succ h ih =>
    rw [evaluar]
    split
    · rfl
    rw [ih,ih,Nat.pow_succ,Nat.mul_left_comm (8^h) 2,Nat.mul_right_comm (8^h) 8 l]
    omega

theorem identidad (p : Regla) (h a q l : Nat) :
    evaluar p triple h a q l+8^h*doble a q l =
    evaluar p doble h a q l+8^h*triple a q l := by
  induction h generalizing a q l with
  | zero => simp [evaluar,Nat.add_comm]
  | succ h ih =>
    simp only [evaluar]
    split
    · omega
    have u := ih a (2*q) (2*l)
    have v := ih (3*a) (2*q+a) (2*l)
    unfold triple doble at *
    rw [Nat.pow_succ']
    simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm (8^h) 2,
      Nat.mul_left_comm (8^h) 3] at u v ⊢
    omega

theorem raiz (p : Regla) (h : Nat) :
    evaluar p triple h 1 0 1=evaluar p doble h 1 0 1+8^h := by
  have v := identidad p h 1 0 1
  unfold doble triple at *
  simp only [Nat.zero_add,Nat.mul_one] at v
  omega

theorem cuadrado (a b : Nat) : 2*a*b≤a*a+b*b := by
  rcases Nat.le_total a b with t|t
  · have p := Nat.mul_le_mul_left a t
    have q := Nat.mul_le_mul_right b t
    have z := Nat.mul_le_mul_left (b-a) t
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at z
    rw [Nat.mul_assoc]
    omega
  have p := Nat.mul_le_mul_left b t
  have q := Nat.mul_le_mul_right a t
  have z := Nat.mul_le_mul_left (a-b) t
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at z
  rw [Nat.mul_comm b a] at p q
  rw [Nat.mul_assoc]
  omega

end CompensaTernaria
#print axioms CompensaTernaria.total
#print axioms CompensaTernaria.identidad
#print axioms CompensaTernaria.raiz
#print axioms CompensaTernaria.cuadrado
