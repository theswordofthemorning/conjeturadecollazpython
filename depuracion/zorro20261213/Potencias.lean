/- Tritonas. Para enlazar la pareja de 2^(2k+1) hace falta
   una llegada a uno con exceso de impares en una cola acotada. -/
import PlazoLogaritmico
namespace TresMarcas.Ultimo.Potencias
open Salidas Reinicios

theorem unoDos (j : Nat) :
    (iterar j 1=1 ∧ 2*Reinicios.peso j 1=j ∧ iterar j 2=2 ∧ 2*Reinicios.peso j 2=j) ∨
    (iterar j 1=2 ∧ 2*Reinicios.peso j 1=j+1 ∧ iterar j 2=1 ∧ 2*Reinicios.peso j 2+1=j) := by
  induction j with
  | zero => exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  | succ j ih =>
    simp only [iterar,Reinicios.peso,show T 1=2 by rfl,show T 2=1 by rfl]
    rcases ih with h|h
    · right; omega
    left; omega

theorem potencia (j : Nat) : iterar j (2^j)=1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ',iterar,Salidas.paso (2^j) (Or.inl rfl),ih]

theorem pareja (k : Nat) :
    iterar (2*k+1) (3*2^(2*k+1)+2)=1+3^(k+1) := by
  have a := alzar (2*k+1) 2 3
  have b := unoDos (2*k+1)
  rw [show 3*2^(2*k+1)+2=2+2^(2*k+1)*3 by rw [Nat.mul_comm 3]; omega,a.1,
      show iterar (2*k+1) 2=1 by omega,show Reinicios.peso (2*k+1) 2=k by omega,Nat.pow_succ]

theorem cota {x j b : Nat} (u : x≤2^j*b) : iterar j x≤3^Reinicios.peso j x*b := by
  induction j generalizing x b with
  | zero => simpa [iterar,Reinicios.peso] using u
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at u
    rw [iterar,Reinicios.peso,Nat.pow_add,Nat.mul_comm (3^(x%2)),Nat.mul_assoc]
    apply ih
    rw [Nat.mul_left_comm]
    unfold T
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e] <;> omega

theorem separa {u j : Nat} (a : iterar j u=1) : u=2^j ∨ 3*u≤2^j := by
  induction j generalizing u with
  | zero => simp only [iterar] at a; omega
  | succ j ih =>
    rw [iterar] at a
    rw [Nat.pow_succ]
    have g := piso a
    have h := ih a
    unfold T at g h
    split at g <;> split at h <;> omega

theorem distinto {j k z : Nat} (a : iterar j z=1)
    (b : iterar j (3*z+2)=1+3^(k+1))
    (l : j<2*k+1 ∨ (j=2*k+1 ∧ z<2^(2*k+1))) :
    3*z+2≤2^j := by
  have h := unoDos j
  rcases separa a with e|e
  · rw [e,Nat.mul_comm 3,Nat.add_comm _ 2,(alzar j 2 3).1] at b
    rcases h with h|h
    · rw [Nat.pow_succ] at b; omega
    have lt : Reinicios.peso j 2<k := by
      rcases l with l|⟨rfl,d⟩ <;> omega
    have u := Nat.pow_lt_pow_right (by decide : 1<3) lt
    rw [Nat.pow_succ] at b
    omega
  apply Nat.le_of_not_gt
  intro g
  have aux : ∀ i : Nat, ¬3 ∣ 2^i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  have nd := aux j
  have e' : 3*z+2=1+2^j*1 := by omega
  rw [e',(alzar j 1 1).1,Nat.mul_one] at b
  have d : Reinicios.peso j 1<k+1 := by
    rcases l with l|⟨rfl,_⟩
    · omega
    have t : iterar (2*k+1) 1=2 := by omega
    rw [t,show Reinicios.peso (2*k+1) 1=k+1 by omega] at b
    omega
  have u := Nat.pow_lt_pow_right (by decide : 1<3) d
  have v := Nat.pow_le_pow_right (by decide : 0<3) (show Reinicios.peso j 1≤k by omega)
  rw [Nat.pow_succ] at b
  have w := Nat.pow_pos (by decide : 0<3) (n:=k)
  omega


theorem recorta {v j m : Nat} (a : iterar j v=1+3^m) (b : m≤Reinicios.peso j v) :
    ∃ l w, l≤j ∧ iterar l w=1 ∧ Reinicios.peso l w=m := by
  induction j using Nat.strongRecOn generalizing v with
  | ind j ih =>
    by_cases e : Reinicios.peso j v=m
    · have gt : 2^j<v := by
        apply Nat.lt_of_not_ge
        intro u
        have g := cota (b:=1) (j:=j) (x:=v) (by omega)
        rw [a,e] at g
        omega
      have f : v=v-2^j+2^j*1 := by omega
      have h := alzar j (v-2^j) 1
      rw [←f,e,a,Nat.mul_one (3^_)] at h
      have t := h.1
      rw [←h.2] at t
      exact ⟨j,v-2^j,by omega,by omega,by omega⟩
    cases j with
    | zero => simp only [Reinicios.peso] at e b; omega
    | succ j =>
      rw [iterar] at a
      rw [Reinicios.peso] at e b
      obtain ⟨l,w,d,g,r⟩ := ih j (by omega) a (by omega)
      exact ⟨l,w,by omega,g,r⟩

theorem exceso {v j k : Nat} (a : iterar j v=1+3^(k+1)) (b : v≤2^j) :
    ∃ l w, l<j ∧ iterar l w=1 ∧ Reinicios.peso l w=k+1 := by
  have g := cota (b:=1) (j:=j) (x:=v) (by omega)
  have t : k+1<Reinicios.peso j v := by
    apply Nat.lt_of_not_ge
    intro h
    have f := Nat.pow_le_pow_right (by decide : 0<3) h
    omega
  cases j with
  | zero => simp only [Reinicios.peso] at t; omega
  | succ j =>
    rw [iterar] at a
    rw [Reinicios.peso] at t
    obtain ⟨l,w,d,u,r⟩ := recorta a (by omega : k+1≤Reinicios.peso j (T v))
    exact ⟨l,w,by omega,u,r⟩

theorem necesario {k : Nat} (m : Mejora (2*k+1) (2^(2*k+1))) :
    ∃ l w, l≤2*k ∧ iterar l w=1 ∧ Reinicios.peso l w=k+1 := by
  obtain ⟨z,j,_,_,lt,c⟩ := m
  unfold Coincide at c
  rw [potencia,pareja] at c
  rcases c with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨l,w,d,e,f⟩ := exceso b.symm (distinto a.symm b.symm lt)
    exact ⟨l,w,by omega,e,f⟩
  have g := piso a.symm
  obtain ⟨l,w,d,e,f⟩ := exceso b.symm (by omega)
  exact ⟨l,w,by omega,e,f⟩

#print axioms pareja
#print axioms cota
#print axioms distinto
#print axioms recorta
#print axioms necesario
end TresMarcas.Ultimo.Potencias
