/- Si el centro lee un impar, llegarle por un par exige visitar
   el derecho 1 anterior. Si lee el par del bloque sólo admite un par. -/
import AntesBloque
import MesetaBloque
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2700000
attribute [local irreducible] iterar peso T

theorem fuerzaPar {n h p y : Nat} (g : 9*2^(h+1)<3^p) (u : y%3=1)
    (a : Listo n (h+1) p y) : Listo n h p (2*y) := by
  obtain ⟨m,j,l,b,r,w,c⟩ := a
  cases j with
  | zero =>
    rw [show peso 0 m=0 by simp [peso],Nat.sub_zero,Nat.pow_zero,Nat.one_mul] at c
    omega
  | succ j =>
    rw [(ultimo j m).1] at r
    rw [(ultimo j m).2] at w c
    rcases marcha (iterar j m) with ⟨a,f⟩|⟨a,f⟩
    · rw [a,Nat.add_zero (peso j m),Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at c
      exact ⟨m,j,l,b,by omega,by omega,by omega⟩
    · omega

theorem pasaImpar {n h : Nat} (p : iterar h n%2=1) (g : 2^(h+1)<3^peso (h+1) n)
    (a : Falla n h) : ¬Listo n (h+1) (peso (h+1) n+2) (iterar (h+1) n) := by
  have t : 3*iterar h n+1=2*T (iterar h n) := by
    rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega
  rintro ⟨m,j,l,b,r,w,c⟩
  cases j with
  | zero =>
    rw [show peso 0 m=0 by simp [peso],Nat.sub_zero,Nat.pow_zero,Nat.one_mul,
        Nat.pow_add 3 _ 2] at c
    omega
  | succ j =>
    rw [(ultimo j m).1,(ultimo h n).1] at r
    rw [(ultimo j m).2,(ultimo h n).2,p,show peso h n+1+2=peso h n+2+1 by omega] at w c
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ 2 h] at c
    rcases marcha (iterar j m) with ⟨u,f⟩|⟨u,f⟩
    · rw [u,Nat.add_zero (peso j m)] at c
      exact a.2.1 ⟨m,j,l,b,by omega,by omega,by omega⟩
    · rw [u,Nat.add_sub_add_right] at c
      exact a.1 ⟨m,j,l,b,by omega,by omega,by omega⟩

theorem pasaPar {n h : Nat} (p : iterar h n%2=0) (g : 2^(h+1)<3^peso (h+1) n)
    (u : iterar h n%3=2) (a : SinDos n h) :
    ¬Listo n (h+1) (peso (h+1) n+2) (iterar (h+1) n) ∧
    ¬Listo n (h+1) (peso (h+1) n+2+1) (3*iterar (h+1) n+1) := by
  have v : 2*iterar (h+1) n=iterar h n := by
    rw [(ultimo h n).1]; unfold T; rw [if_pos p]; omega
  have t : peso (h+1) n=peso h n := by rw [(ultimo h n).2,p,Nat.add_zero]
  have b : 9*2^(h+1)<3^(peso (h+1) n+2) := by rw [Nat.pow_add 3 _ 2]; omega
  constructor
  · intro f
    have w := fuerzaPar b (by omega) f
    rw [v,t] at w
    exact a.1 w
  · intro f
    have w := fuerzaPar (by rw [Nat.pow_succ]; omega :
      9*2^(h+1)<3^(peso (h+1) n+2+1)) (by omega) f
    rw [show 2*(3*iterar (h+1) n+1)=3*iterar h n+2 by omega,t] at w
    exact a.2 w

theorem escalaCentro {s E i w : Nat} (a : 1≤s) (p : 11≤w) :
    2^(16+s+(4*E+i+1))<3^(w+s+(3*E+i)) := by
  have t := Nat.pow_le_pow_left (by decide : 2≤3) (s-1+i)
  have b := Nat.pow_le_pow_left (by decide : 2^4≤3^3) E
  have h := Nat.mul_le_mul b t
  have l := Nat.mul_lt_mul_of_pos_right (by decide : 2^18<3^12)
    (Nat.mul_pos (Nat.pow_pos (n:=E) (by decide : 0<3^3)) (Nat.pow_pos (n:=s-1+i) (by decide : 0<3)))
  have z := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^18) h) l
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at z
  rw [show 16+s+(4*E+i+1)=18+(4*E+(s-1+i)) by omega]
  exact Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms pasaImpar
#print axioms pasaPar
#print axioms escalaCentro
end RamaImpar
