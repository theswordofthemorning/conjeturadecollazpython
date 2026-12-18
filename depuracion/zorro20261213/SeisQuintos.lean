/- Comprobaciones aritméticas del comienzo, la visita excepcional
   y los márgenes de la construcción de seis quintos. -/
import VentanaTernaria
namespace SeisQuintos
open VentanaTernaria

theorem sinCancelacion {l : List Bool} (h : 2 ≤ l.length) :
    4*aporte (l ++ [false])+2^(l.length+1) ≠ 4*factor (l ++ [false]) := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le h
  have o := impar (l ++ [false])
  rw [abrir,e, show 2+n+1=3+n by omega, Nat.pow_add]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem borde (x Y Z : Nat) (r u : Nat) (a : 81*x+21=2^r*u)
    (b : Y+1=3^r*u) (c : 4*Z+1=3*(Y+1)) (v : 3 ∣ u) :
    3^r*(81*x+21)=2^r*(Y+1) ∧
    2^(r+1)*(u/3)=54*x+14 ∧ 4*Z+1=3^(r+1)*u := by
  refine ⟨?_,?_,?_⟩
  · rw [a,b,Nat.mul_left_comm]
  · obtain ⟨j,rfl⟩ := v
    have h : 3*j/3=j := by omega
    rw [Nat.mul_left_comm] at a
    rw [h,Nat.pow_succ',Nat.mul_assoc]
    omega
  · rw [c,b,Nat.pow_succ',Nat.mul_assoc]

theorem resto (x y : Nat) (a : 16*y=9*x+5) : (y+1)%3=0 ∧ (y+1)%9≠0 := by
  omega

theorem potencias :
    2^1000 < 3^631 ∧ 2^271 < 3^171 ∧ 2^1359 < 3^858 ∧ 2^11 < 3^7 := by
  decide +kernel

theorem margenes (h R J l : Nat) (g : 4994*l ≤ 1000*h) (j : 2*J ≤ 7*(l+28)+1)
    (e : R+l+J+2=h) (t : 40000 ≤ l) :
    49*l ≤ 100*R ∧ 399*l ≤ 100*(R+J) ∧
    ∀ a z : Nat, J=a+z → 100*z < 64*l →
      3350*l ≤ 1000*(R+a) ∧
      19*l+359*l+631*l+2341*l ≤ 1000*(R+a) := by
  refine ⟨by omega, by omega, ?_⟩
  intro a z f g
  omega

theorem longitud (k J L : Nat) (u : 7*L ≤ 2*J) (v : k+28=J+L)
    (z : 2*J ≤ 7*L+1) (p : 28≤L) : 2^(k+1+(L-4)) < 3^J := by
  have e : 2^(11*L) < 3^(7*L) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have g := Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) u)
  have y : 2^(2*(k+1+(L-4))) < 3^(2*J) := by
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) g
  rw [Nat.mul_comm 2, Nat.mul_comm 2 J,Nat.pow_mul,Nat.pow_mul] at y
  apply Nat.lt_of_not_ge
  intro f
  exact Nat.not_le_of_gt y (Nat.pow_le_pow_left f 2)

#print axioms longitud
#print axioms sinCancelacion
#print axioms borde
#print axioms resto
#print axioms potencias
#print axioms margenes
end SeisQuintos
