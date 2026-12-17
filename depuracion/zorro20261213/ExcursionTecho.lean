/- Ningún múltiplo fijo del origen basta para conectar siempre con un menor. -/
import FamiliaTecho
import VentanasVisita
namespace ExcursionTecho
open Salidas TechoTerminal MinimosTecho FamiliaTecho
variable {k C : Nat}

theorem cuadrado (b : 4≤k) : k*k≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases g : 4≤k
    · have := ih g
      have := Nat.mul_le_mul_right k g
      rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
      omega
    rw [show k=3 by omega]
    decide

theorem cota (b : 4≤k) (a : 24*C≤k) : C*ancho k≤techo k := by
  have g := Nat.mul_le_mul_right k a
  have v := Nat.mul_le_mul_left C (by omega : 1≤k)
  have p := cuadrado b
  have h : C*(8*(12*k+12))≤2^k*9 := by
    rw [Nat.mul_left_comm C 8,Nat.mul_add C,Nat.mul_left_comm C 12]
    rw [Nat.mul_assoc 24] at g
    omega
  have w := Nat.mul_le_mul_left (4^k) h
  have u : 4^k*2^k≤9^k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  unfold ancho techo
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc ((2^2)^k),Nat.mul_left_comm C,Nat.pow_succ 9]
  rw [← Nat.mul_assoc (4^k) (2^k) 9] at w
  exact Nat.le_trans w (Nat.mul_le_mul_right _ u)

theorem grande (a : ancho k≤techo k) :
    ∃ m, k≤m ∧ m≤ancho k ∧ Minimo (techo k) m := by
  obtain ⟨f,h,u⟩ := distintos a
  apply Classical.byContradiction
  intro p
  have y : ∀ i, i<k+1 → f i<k := by
    intro i z
    exact Nat.lt_of_not_le (fun v => p ⟨f i,v,h _ (by omega)⟩)
  have r := Franjas.palomar f y (fun i j d e => u i j d (by omega))
  omega

theorem ilimitada (C L : Nat) :
    ∃ m M, L<m ∧ C*m≤M ∧ Minimo M m ∧
      ∀ n, iterar n m<m → ∃ i, i<n ∧ C*m<iterar i m := by
  let k := 24*(C+1)+L
  have y : (C+1)*ancho k≤techo k := cota (by unfold k; omega) (by unfold k; omega)
  rw [Nat.succ_mul] at y
  obtain ⟨m,g,b,u⟩ := grande (by omega : ancho k≤techo k)
  have z := Nat.mul_le_mul_left C b
  have w : C*m≤techo k := by omega
  refine ⟨m,techo k,by unfold k at g; omega,w,u,?_⟩
  intro n h
  obtain ⟨i,o,q⟩ := excursion u h
  exact ⟨i,o,by omega⟩

end ExcursionTecho
#print axioms Franjas.palomar
#print axioms ExcursionTecho.cuadrado
#print axioms ExcursionTecho.cota
#print axioms ExcursionTecho.grande
#print axioms ExcursionTecho.ilimitada
