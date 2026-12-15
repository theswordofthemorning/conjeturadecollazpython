/- Retroceder un impar del centro sin un par intermedio. -/
import ZonaVariable
namespace RamaImpar
set_option maxHeartbeats 3500000

theorem zonaImpar {r R D b S F : Nat} (z : Zona r R D)
    (s : S=2^b*R) (f : 3*F+1=2^b*(2*D+1+R)) :
    Zona (r+1) S F ∧ 4*F<5*S := by
  have p := Nat.two_pow_pos b
  have a := z.grande
  have d := z.piso
  have l := z.par
  have h : 2≤S := by
    have := Nat.le_mul_of_pos_left R p
    omega
  have e : S%2=0 := by rw [s,Nat.mul_mod,l]; omega
  have g := Nat.le_mul_of_pos_left (2*D+1+R) p
  have u := Nat.mul_le_mul_left (2^b) (estrecha z)
  have y := Nat.mul_le_mul_left (2^b) z.bajo
  have t := f
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^b) 2,←s] at t
  rw [Nat.mul_add,Nat.mul_left_comm (2^b) 8,Nat.mul_comm (2^b) 4,
      Nat.mul_left_comm (2^b) 11,←s] at u
  rw [Nat.mul_left_comm (2^b) (suelo r),←s,Nat.mul_left_comm (2^b) 11] at y
  have alto : 4*F<5*S := by omega
  refine ⟨⟨h,e,by omega,?_,by omega,?_,by omega,?_,?_,?_⟩,alto⟩
  · by_cases q : r=0
    · subst r
      change 2*S≤11*(2^b*D) at y
      change 5*S≤11*F
      omega
    · have aa : suelo (r+1)=7 := by unfold suelo; split <;> (try split) <;> omega
      rw [aa]
      unfold suelo at y
      split at y <;> (try split at y) <;> omega
  · intro eq
    have v := imparFactor (show (2^b*(2*D+1+R))%2=1 by omega)
    rw [v,Nat.one_mul] at s f
    have := z.mismo (by omega)
    omega
  · intro eq no
    omega
  · intro _ eq no
    have v := imparFactor (show (2^b*(2*D+1+R))%2=1 by omega)
    rw [v,Nat.one_mul] at s f
    exact z.ocho (by omega) (by omega)
  · intro k eq no
    have v := dobleFactor (show 2^b*(2*D+1+R)=34 by omega) (by omega)
    rw [v] at s f
    exact z.ochoUno (by omega) (by omega) (by omega)

#print axioms zonaImpar
end RamaImpar
