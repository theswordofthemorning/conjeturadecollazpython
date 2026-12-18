/- Parámetros de la palabra en orden inverso. El primer bit de la lista
   representa la última entrada en T. -/
import TerminalesHuella
namespace VentanaTernaria
open TerminalesHuella

def aporte : List Bool → Nat
  | [] => 0
  | false::l => aporte l
  | true::l => 3*aporte l + 2^l.length

def factor : List Bool → Nat
  | [] => 1
  | false::l => factor l
  | true::l => 3*factor l

def pares : List Bool → Nat
  | [] => 1
  | false::l => 2*pares l
  | true::l => pares l

theorem cota (l : List Bool) :
    aporte l + 2^l.length ≤ factor l * pares l := by
  induction l with
  | nil => decide
  | cons b l ih =>
    cases b <;> simp only [aporte, factor, pares, List.length_cons, Nat.pow_succ']
    · rw [Nat.mul_left_comm]; omega
    · rw [Nat.mul_assoc]; omega

theorem abrir (l : List Bool) (b : Bool) :
    aporte (l ++ [b]) = 2*aporte l + if b then factor l else 0 := by
  induction l with
  | nil => cases b <;> decide
  | cons c l ih =>
    cases c <;> simp only [List.cons_append,aporte,factor,List.length_append,
      List.length_cons,List.length_nil,Nat.pow_succ',ih]
    all_goals split <;> omega

theorem impar (l : List Bool) : factor l % 2 = 1 := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp only [factor] <;> omega

theorem inyectivo {l r : List Bool} (u : l.length=r.length)
    (g : aporte l.reverse=aporte r.reverse)
    (f : factor l.reverse=factor r.reverse) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons b l ih =>
    cases r with
    | nil => simp at u
    | cons c r =>
      have fin (j : List Bool) (a : Bool) :
          factor (j ++ [a]) = if a then 3*factor j else factor j := by
        induction j with
        | nil => cases a <;> decide
        | cons k j z =>
          cases k <;> cases a <;> simp_all only [List.cons_append,factor,
            Bool.false_eq_true, ↓reduceIte] <;> omega
      simp only [List.length_cons,Nat.succ.injEq] at u
      simp only [List.reverse_cons,abrir,fin] at g f
      have := impar l.reverse
      have := impar r.reverse
      cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at g f
      · rw [ih u (by omega) (by omega)]
      · omega
      · omega
      · rw [ih u (by omega) (by omega)]

theorem ciclo (l : List Bool) (v : Nat)
    (e : aporte l + 2^l.length*v = 7*factor l) : v=7 ∨ v=10 ∨ v=5 := by
  induction l generalizing v with
  | nil => simp [aporte,factor] at e; omega
  | cons b l ih =>
    cases b <;> simp only [aporte,factor,List.length_cons,Nat.pow_succ'] at e
    · have := ih (2*v) (by rw [Nat.mul_left_comm]; rw [Nat.mul_assoc] at e; omega)
      omega
    · rw [Nat.mul_assoc] at e
      have t : (2^l.length*(1+2*v))%3=0 := by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^l.length) 2]
        omega
      have := tres t
      have k : 3*((1+2*v)/3)=1+2*v := by omega
      have d := Nat.mul_left_comm (2^l.length) 3 ((1+2*v)/3)
      rw [k,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^l.length) 2] at d
      have := ih ((1+2*v)/3) (by omega)
      omega

theorem mitad (l : List Bool) :
    2*aporte l + 2^l.length ≠ 14*factor l := by
  intro e
  cases l with
  | nil => simp [aporte,factor] at e
  | cons b l =>
    cases b <;> simp only [aporte,factor,List.length_cons,Nat.pow_succ'] at e
    · have := ciclo l 1 (by rw [Nat.mul_one]; omega)
      omega
    · have t : (2^l.length*2)%3=0 := by omega
      have := tres t
      omega

theorem cuarto (l : List Bool) :
    4*aporte l + 2^l.length ≠ 28*factor l := by
  intro e
  cases l with
  | nil => simp [aporte,factor] at e
  | cons b l =>
    have := mitad l
    cases b <;> simp only [aporte,factor,List.length_cons,Nat.pow_succ'] at e <;> omega

#print axioms cota
#print axioms inyectivo
#print axioms cuarto
end VentanaTernaria
