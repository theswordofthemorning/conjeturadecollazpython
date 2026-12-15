/- Pesos de los dos visitantes de la terna y su disponibilidad afín. -/
import ListoAfin
import MinimoDirecto
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

theorem listos29 {n s d q t : Nat} (hn : 5≤n) (sd : s=9+d)
    (x : iterar 16 n+1=2^s*q) (b : 3^d*q=288248217+2^29*t) :
    Listo n (16+s+29) (peso 16 n+2+s+5) (2567997+3^14*t-1) ∧
    Listo n (16+s+29) (peso 16 n+2+s+7) (23111973+3^16*t-1) := by
  have c : 2≤2^d*q := by
    cases d with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at b ⊢; omega
    | succ d =>
      have p : 0<q := by
        cases q with
        | zero => rw [Nat.mul_zero] at b; omega
        | succ => omega
      have := Nat.mul_pos (Nat.two_pow_pos d) p
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
  rw [sd,Nat.pow_add,Nat.mul_assoc] at x
  have y := disponible hn (by decide : 8≤8) (by omega : 2≤2*(2^d*q)) (by omega)
  have z := disponible hn (by decide : 8≤9) c x
  have a := sigueListo y (1+d)
  have f := sigueListo z d
  have u : 2*(2^d*q)-1+1=2^(1+d)*q := by rw [Nat.pow_add,Nat.mul_assoc]; omega
  have v : 2^d*q-1+1=2^d*q := by omega
  have l := unos u
  have r := unos v
  rw [Nat.pow_add,Nat.mul_assoc,b] at l
  rw [b] at r
  rw [pesoUnos (show 2^(1+d) ∣ 2*(2^d*q)-1+1 from ⟨q,u⟩),
      show iterar (1+d) (2*(2^d*q)-1)=864744650+2^29*(3*t) by omega] at a
  rw [pesoUnos (show 2^d ∣ 2^d*q-1+1 from ⟨q,v⟩),
      show iterar d (2^d*q-1)=288248216+2^29*t by omega] at f
  have ga := sigueListo a 29
  have gf := sigueListo f 29
  obtain ⟨i,j,_,_,k,m⟩ := valores29
  rw [(alzar 29 864744650 _).1,(alzar 29 864744650 _).2,i,j,
      show 16+8+(1+d)=16+s by omega,
      show peso 16 n+2+(1+d)+13=peso 16 n+2+s+5 by omega,
      show 2567996+3^13*(3*t)=2567997+3^14*t-1 by omega] at ga
  rw [(alzar 29 288248216 _).1,(alzar 29 288248216 _).2,k,m,
      show 16+9+d=16+s by omega,
      show peso 16 n+2+d+16=peso 16 n+2+s+7 by omega,
      show 23111972+3^16*t=23111973+3^16*t-1 by omega] at gf
  exact ⟨ga,gf⟩

theorem elige {n h p u : Nat} (hu : u%2=1)
    (a : Listo n h p (u-1)) (b : Listo n h (p+2) (9*u-1)) :
    Listo n (h+2) (p+1+peso 2 (3*u-1)) (iterar 2 (3*u-1)) := by
  by_cases l : u%4=3
  · have g := gemelos l
    have t := sigueListo a 2
    rwa [g.1,g.2,←Nat.add_assoc] at t
  · have h1 : (3*u)%4=3 := by omega
    have g := gemelos h1
    rw [show 3*(3*u)=9*u by omega] at g
    have t := sigueListo b 2
    rw [g.1,g.2,show p+1+(1+peso 2 (9*u-1))=p+2+peso 2 (9*u-1) by omega]
    exact t

#print axioms listos29
#print axioms elige
end RamaImpar
