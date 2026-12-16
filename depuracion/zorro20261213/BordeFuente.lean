/- En h=11 y h=12 ni siquiera el conjunto completo de lados alcanza
   a tiempo la bifurcación del terminal 131071. -/
import MaximoFuente
import VentanasHuella
namespace BordeFuente
open Salidas TerminalesHuella RelojFuente ComponenteTerminal VentanasHuella

theorem disyuncion (x i : Nat) :
    (∃ u, x+1=2^i*u ∧ iterar i x+1=3^i*u) ∨
    2^i*(3*(iterar i x+1))≤3^i*(x+2) := by
  induction i generalizing x with
  | zero => exact Or.inl ⟨x+1,by simp,by simp [iterar]⟩
  | succ i ih =>
    rw [iterar,Nat.pow_succ',Nat.pow_succ']
    by_cases h : x%2=0
    · right
      have t : x+2=2*(T x+1) := by unfold T;split <;> omega
      rw [t,Nat.mul_assoc,Nat.mul_left_comm (2^i) 3,Nat.mul_assoc,Nat.mul_left_comm (3^i) 2]
      have := techo (T x) i
      omega
    have e : 2*(T x+1)=3*(x+1) := by unfold T;split <;> omega
    rcases ih (T x) with ⟨u,p,q⟩|p
    · left
      have b := TerminalesHuella.tres (n:=i) (u:=u) (by omega)
      have f : u=3*(u/3) := by omega
      rw [f,Nat.mul_left_comm] at p q
      exact ⟨u/3,by rw [Nat.mul_assoc];omega,by rw [Nat.mul_assoc];omega⟩
    right
    have t := Nat.mul_le_mul_left (3^i) (show 2*(T x+2)≤3*(x+2) by omega)
    rw [Nat.mul_left_comm (3^i) 2,Nat.mul_left_comm (3^i) 3] at t
    rw [Nat.mul_assoc,Nat.mul_assoc 3 (3^i)]
    omega

theorem doce : ¬Usado 8192 14 86093441 := by
  rintro ⟨x,i,⟨k,g,p⟩,l,r⟩
  have h : x=9*k+2 ∨ x=81*k+20 := p
  have b := limite (positivo (a:=x) (by omega) i) r
  by_cases c : i≤12
  · have := ampliar (techo x i) c
    omega
  rcases disyuncion x i with ⟨u,f,t⟩|w
  · rcases (show i=13 ∨ i=14 by omega) with rfl|rfl <;> omega
  have := ampliar w l
  omega

theorem once : ¬Usado 4096 13 86093441 := by
  rintro ⟨x,i,⟨k,g,p⟩,l,r⟩
  exact doce ⟨x,i,⟨k,by omega,p⟩,by omega,r⟩

#print axioms disyuncion
#print axioms doce
#print axioms once
end BordeFuente
