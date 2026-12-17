/- Conservar las potencias disponibles al invertir un paso par.
   El margen sobre la órbita de 20 es el mismo que en EntradaMenor. -/
import EntradaMenor

namespace ReservaTernaria
open Salidas EntradaMenor

theorem retirar {d k a u n c : Nat} (e : iterar d a=u+3^c*(27*n))
    (p : 0<u) (z : Margen k u (iterar d a)) (l : (u+1)*2^d≤3*3^c) :
    ∃ b m, 0<b ∧ a=b+27*m ∧ Margen k b a := by
  induction d generalizing u n c with
  | zero =>
    rw [Nat.mul_left_comm] at e
    exact ⟨u,_,p,e,z⟩
  | succ d ih =>
    rw [Nat.pow_succ 2,← Nat.mul_assoc] at l
    have s : 0<c := by
      have b := Nat.mul_le_mul_left (u+1) (Nat.pow_le_pow_right (by decide : 0<2)
        (Nat.zero_le d))
      cases c with
      | zero => omega
      | succ => omega
    have b : T (iterar d a)=iterar (d+1) a := by rw [sumar d 1]; rfl
    rw [← b] at e z
    by_cases j : iterar d a%2=0
    · have r : iterar d a=2*T (iterar d a) := by unfold T; split <;> omega
      apply ih (u:=2*u) (c:=c) (n:=2*n) _ (by omega) (margen (by omega) ?_) _
      · rw [Nat.mul_left_comm 27 2,Nat.mul_left_comm (3^c) 2]; omega
      · rw [paso (x:=2*u) u (by omega)]
        exact z
      · have g := Nat.mul_le_mul_right (2^d) (show 2*u+1≤2*(u+1) by omega)
        rw [Nat.mul_assoc] at g
        omega
    · have r : 3*iterar d a+1=2*T (iterar d a) := by unfold T; split <;> omega
      cases c with
      | zero => omega
      | succ c =>
        rw [Nat.pow_succ',Nat.mul_assoc] at e
        apply ih (u:=(2*u-1)/3) (c:=c) (n:=2*n) _ (by omega) (margen (by omega) ?_) _
        · rw [Nat.mul_left_comm 27 2,Nat.mul_left_comm (3^c) 2]; omega
        · rw [paso (x:=(2*u-1)/3) u (by omega)]
          exact z
        · rw [Nat.pow_succ' (m:=3)] at l
          have g : 3*(((2*u-1)/3+1)*2^d)=2*((u+1)*2^d) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc,show 3*((2*u-1)/3+1)=2*(u+1) by omega]
          omega

theorem posterior {k i d a v r : Nat} (e : 9*k+2+1=2^i*v) (c : 3^(r+1) ∣ k)
    (l : 2^d≤3^r) (h : iterar (d+i) a=iterar i (9*k+2)) : Saldo k a := by
  rw [sumar] at h
  obtain ⟨q,m,⟨w,s⟩,f,g⟩ := formaPotencia (show iterar i (iterar d a)+1=3^i*v by
    rw [h]; exact Triangulo.racha _ _ _ e)
  rw [← e,show 9*k+2+1=9*k+3 by omega,Nat.mul_add,Nat.mul_left_comm q (9:Nat),
      Nat.mul_comm q 3] at g
  unfold Forma at f
  let u := 3*q-m
  have b : u=2 ∨ u=7 ∨ 20<u := by unfold u; omega
  have t : u+1≤3*q := by unfold u; omega
  have j : iterar d a=u+9*(q*k) := by unfold u; omega
  have z : Margen k u (iterar d a) := by
    have y := Nat.mul_le_mul_right k t
    rw [Nat.mul_assoc] at y
    unfold Margen; omega
  obtain ⟨p,y⟩ := c
  have x : iterar d a=u+3^(w+r)*(27*p) := by
    rw [j,y,Nat.pow_add 3 w,Nat.pow_succ 3 r,s,Nat.mul_assoc (3^r),
        Nat.mul_assoc (3^w),Nat.mul_left_comm 9 (3^w),Nat.mul_left_comm 9 (3^r)]
    simp only [← Nat.mul_assoc 9 3]
  have ll : (u+1)*2^d≤3*3^(w+r) := by
    rw [Nat.pow_add, ← s, ← Nat.mul_assoc]
    exact Nat.mul_le_mul t l
  obtain ⟨b',m',hb,ha,hz⟩ := retirar x (by omega) z ll
  exact saldo hb ha hz

theorem barrera {k i j a v r : Nat} (e : 9*k+2+1=2^i*v)
    (c : 3^(r+1) ∣ k) (l : 2^(j-i)≤3^r) (h : iterar j a=iterar i (9*k+2)) :
    Saldo k a := by
  by_cases b : i≤j
  · exact posterior e c l (by rw [show j-i+i=j by omega]; exact h)
  · rw [show i=j+((i-j-1)+1) by omega] at e h
    exact anterior e h

#print axioms retirar
#print axioms barrera
end ReservaTernaria
