import Reinicios

/- Codex B. El quinto paso es necesario si se pide conservar el mismo
   visitante y el mismo desplazamiento de relojes. -/
namespace CodexBCincoJusta
open Salidas Reinicios
set_option maxHeartbeats 2000000

def primero (r b y : Nat) :=
  ∀ t, let X:=r+589824*(b+3^14*t)
       let Y:=y+2^41*t
       0<Y ∧ Y<X ∧ iterar 30 Y=iterar 5 X ∧
       ∀ i<5, iterar (25+i) Y ≠ iterar i X

theorem general {r b y : Nat} (l : 0<y) (h : y<r+589824*b)
    (c : iterar 30 y=iterar 5 (r+589824*b))
    (p : peso 30 y=21) (e : peso 5 (r+589824*b)=5)
    (i : iterar 29 y%2=0) (j : iterar 4 (r+589824*b)%2=1) :
    primero r b y := by
  intro t
  dsimp only
  let x:=r+589824*b
  have hx : r+589824*(b+3^14*t)=x+2^5*(2^11*3^16*t) := by
    unfold x
    rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc 589824 (3^14),
        ←Nat.mul_assoc (2^5)]
  have hy : y+2^41*t=y+2^30*(2^11*t) := by rw [←Nat.mul_assoc (2^30)]
  rw [hx,hy]
  refine ⟨by omega,by unfold x;omega,?_,?_⟩
  · rw [(alzar 30 y (2^11*t)).1,(alzar 5 x (2^11*3^16*t)).1]
    unfold x
    rw [p,e,c,←Nat.mul_assoc (3^21),←Nat.mul_assoc (3^5)]
  intro u hu w
  have a:=congrArg (iterar (4-u)) w
  rw [←sumar,←sumar,show 25+u+(4-u)=29 by omega,Nat.add_sub_of_le (by omega : u≤4)] at a
  rw [show 2^30*(2^11*t)=2^29*(2*(2^11*t)) by rw [←Nat.mul_assoc (2^29)],
      show 2^5*(2^11*3^16*t)=2^4*(2*(2^11*3^16*t)) by rw [←Nat.mul_assoc (2^4)],
      (alzar 29 y _).1,(alzar 4 x _).1,Nat.mul_left_comm (3^peso 29 y) 2,
      Nat.mul_left_comm (3^peso 4 x) 2] at a
  unfold x at a
  omega

theorem uno : primero 524287 32521 14952300543 := by
  apply general <;> decide +kernel

theorem tres : primero 458751 1671467 768475922431 := by
  apply general <;> decide +kernel

#print axioms uno
#print axioms tres
end CodexBCincoJusta
