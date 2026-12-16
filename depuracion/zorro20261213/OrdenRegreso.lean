/- Los dos menores índices en cada fibra se reconocen por
   congruencias. Todos los demás son catorce módulo dieciséis. -/
import ComunRegreso
namespace OrdenRegreso
open Salidas TramoGeneral RegresoTotal RetornoElegido FibraRegreso ComunRegreso

def Segundo (l : Nat) := l%4=2 ∧ l%16≠14

def Perfil (l c : Nat) :=
  (l%4≠2 ∧ (9*l+2=c ∨ 9*l+2=2*c+1)) ∨
  (Segundo l ∧ (9*l+2=4*c ∨ 9*l+2=4*(2*c+1))) ∨
  (l%16=14 ∧ 16*c≤9*l+2)

variable {j e v a l r b : Nat}

theorem ajuste (w : Bloque a j r b) (f : a%9≠8) : a%4≠0 := by
  obtain ⟨_,o,u,g,h,t⟩ := w
  cases r with
  | zero =>
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega
  | succ r => rw [Nat.pow_succ',Nat.mul_assoc] at g;omega

theorem forma (w : Valor j e v) (z : Ficha l j r b) : Perfil l (centro e v) := by
  obtain ⟨i,g⟩ := Nat.exists_eq_add_of_le (FibraRegreso.limite z w).2
  obtain ⟨a,p,⟨m,_,t⟩,y⟩ := z
  have d := ajuste y
  obtain ⟨_,o,u,h,_,f⟩ := y
  have n : 36*j+9=3^(r+b)*(3^(i+1)*v) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show r+b+(i+1)=e+2 by omega,
        Nat.pow_add,Nat.mul_comm (3^e),Nat.mul_assoc]
    have := w.1
    omega
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=r+b)) (f.symm.trans n)
  rw [eq] at h
  by_cases k : p=2
  · subst p
    have s := escalera h
    have q : 0<a := by omega
    have le := RelojFuente.limite q s
    rcases (show r+i=e ∨ r+i=e+1 by omega) with c|c
    · rw [c] at le
      exact Or.inr (Or.inr ⟨by omega,by unfold centro;omega⟩)
    rw [c,Nat.pow_succ',Nat.mul_assoc] at le
    exact Or.inr (Or.inr ⟨by omega,by unfold centro;omega⟩)
  have k1 : a%9≠8 := by
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega
  have u0 := d k1
  have g0 : i=0 := by
    cases i with
    | zero => rfl
    | succ i =>
      rw [show i+1+1=i+2 by omega,Nat.pow_add,Nat.mul_comm (3^i),Nat.mul_assoc,
          Nat.mul_left_comm (2^r)] at h
      omega
  subst i
  change a+1=2^r*(3*v) at h
  have y : a=centro e v ∨ a=2*centro e v+1 := by
    unfold centro
    rcases (show r=e ∨ r=e+1 by omega) with c|c
    · rw [c] at h;omega
    rw [c,Nat.pow_succ',Nat.mul_assoc] at h
    omega
  unfold Perfil Segundo
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> omega

theorem extremos (w : Valor j e v) :
    Bloque (centro e v) j e 1 ∧ Bloque (2*centro e v+1) j (e+1) 0 := by
  have u : 0<v := by have := w.2;omega
  have k := Nat.mul_le_mul_right (3*v) (Nat.two_pow_pos e)
  have o : v%2=1 := by
    have t := congrArg (· % 2) w.1
    rw [Nat.mul_mod (3^e),show 3^e%2=1 by rw [Nat.pow_mod];simp] at t
    omega
  have f : 36*j+9=3^(e+1)*(3*v) := by
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^e)]
    have := w.1
    omega
  have t : centro e v+1=2^e*(3*v) := by unfold centro;omega
  have z : centro e v%3=2 := by rw [Nat.mul_left_comm] at t;omega
  exact ⟨⟨z,by omega,3*v,t,by omega,f⟩,
    ⟨by omega,by omega,3*v,by rw [Nat.pow_succ',Nat.mul_assoc];omega,by omega,f⟩⟩

theorem residuos (w : Valor j e v) : centro e v%9=2 ∨ centro e v%9=5 := by
  have o := w.2
  have d : (2^e*v)%3≠0 := fun z => o (TerminalesHuella.tres z)
  have u : 0<v := by omega
  have k := Nat.mul_le_mul_right v (Nat.two_pow_pos e)
  unfold centro
  rw [Nat.mul_left_comm]
  omega

#print axioms forma
#print axioms extremos
#print axioms residuos
end OrdenRegreso
