/- Recuento uniforme de hojas aceptadas. La decisión de ensayar
   depende sólo de los bits ya observados. Un ensayo lee 1, 00 o 01. -/
import CantidadRegistros
namespace EnsayosRecord

def cola : Nat → Nat → Nat
  | 0,k => if k=0 then 0 else 1
  | r+1,k => 13*cola r k+3*cola r (k-1)

/- h bits restantes, r ensayos pendientes, menos de k éxitos,
   multiplicador requerido a/b y c hojas aceptadas. -/
inductive Arbol : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | vacio {h r k a b} : Arbol h r k a b 0
  | acepta {h k a b} (t : a≤b) : Arbol h 0 (k+1) a b (2^h)
  | paso {h r k a b x y}
      (p : Arbol h r k (2*a) b x) (q : Arbol h r k (2*a) (3*b) y) :
      Arbol (h+1) r k a b (x+y)
  | prueba {h r k a b x y z}
      (p : Arbol (h+1) r k (2*a) (3*b) x)
      (q : Arbol h r k (4*a) b y)
      (s : Arbol h r (k-1) (4*a) (3*b) z) :
      Arbol (h+2) (r+1) k a b (x+y+z)

variable {h r k a b c : Nat}

theorem cota (p : Arbol h r k a b c) :
    a*c*16^r≤b*2^h*cola r k := by
  induction p with
  | vacio => simp
  | acepta t =>
    simp only [cola,Nat.succ_ne_zero,if_false,Nat.pow_zero,Nat.mul_one]
    exact Nat.mul_le_mul_right _ t
  | paso p q u v =>
    rw [Nat.pow_succ]
    grind
  | prueba p q s u v w =>
    rw [Nat.pow_succ] at u
    rw [Nat.pow_add 2 _ 2,Nat.pow_succ 16,cola]
    grind

theorem sinExito (r : Nat) : cola r 1=13^r ∧ cola r 0=0 := by
  induction r with
  | zero => decide
  | succ r ih => simp [cola,ih.1,ih.2,Nat.pow_succ,Nat.mul_comm]

theorem primeros (p : Arbol (h+2) r k a (2*2^h) (4*c)) :
    a*c*16^r≤2*4^h*cola r k := by
  have t := cota p
  rw [Nat.pow_add] at t
  rw [show (4:Nat)=2*2 by decide,Nat.mul_pow]
  grind

end EnsayosRecord
#print axioms EnsayosRecord.cota
#print axioms EnsayosRecord.sinExito
#print axioms EnsayosRecord.primeros
