/- Una cota inferior de la pendiente a partir de un suelo uniforme. -/
import PuertosHuella
namespace MagnitudEnlace
open Salidas TresUnos EntradaDirecta

theorem impar {p z : Nat} (h : 16384≤z) :
    (49152-(p+1))*(3*z+1) ≤ 3*((49152-p)*z) := by
  by_cases b : p≥49152
  · rw [show 49152-(p+1)=0 by omega]; omega
  rw [show 49152-p=(49152-(p+1))+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_add,
      Nat.mul_one,Nat.mul_left_comm _ 3 z]
  omega

theorem cota {a j : Nat} (e : ∀ i, i≤j → 16384≤iterar i a) :
    2^j*((49152-peso j a)*iterar j a) ≤ 49152*(3^(peso j a)*a) := by
  induction j with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have t := ih (fun i l => e i (by omega))
    have u := e j (by omega)
    rw [sumarPeso j 1,sumar j 1,Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_left_comm 2]
    generalize peso j a = p at *
    generalize iterar j a = z at *
    have v : peso 1 z=z%2 := by simp [peso]
    rw [v,show iterar 1 z=T z by rfl]
    by_cases o : z%2=0
    · rw [o,Nat.add_zero,Nat.mul_left_comm 2,show 2*T z=z by unfold T; split <;> omega]
      exact t
    rw [show z%2=1 by omega,Nat.mul_left_comm 2,show 2*T z=3*z+1 by unfold T; split <;> omega,
      Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_left_comm 49152]
    have w := Nat.mul_le_mul_left (2^j) (impar (p:=p) u)
    rw [Nat.mul_left_comm (2^j) 3] at w
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem hueco : ∀ r ∈ List.range 253,
    49152*3^r ≤ 48898*2^((3^r).log2+1) := by decide +kernel

#print axioms impar
#print axioms cota
#print axioms hueco
end MagnitudEnlace
