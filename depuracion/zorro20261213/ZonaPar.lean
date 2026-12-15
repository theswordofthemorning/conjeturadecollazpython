/- Retroceder un impar del centro seguido de un par exige dos
   impares ya deshechos, salvo al comienzo del recorrido inverso. -/
import ZonaImpar
namespace RamaImpar
set_option maxHeartbeats 3000000

theorem zonaPar {r R D b S F k : Nat} (z : Zona r R D) (a : 2≤r)
    (q : R=2^k) (s : 2*S=2^b*R) (f : 3*F+1+2*S=2^b*(2*D+1)) :
    Zona 0 S F ∧ 4*F<5*S := by
  have p := Nat.two_pow_pos b
  have u := z.bajo
  rw [show suelo r=7 by unfold suelo; split <;> (try split) <;> omega] at u
  have d := z.piso
  have m := z.alto
  have j := z.par
  have t : R≠2 := by
    intro no
    rw [show D=2 by omega] at f
    rw [no] at s
    omega
  have v : 4 ∣ R := by
    have i : 2≤k := by
      have h := z.grande
      by_cases x : k=0 ∨ k=1
      · rcases x with rfl|rfl <;> omega
      · omega
    rw [q]
    exact Nat.pow_dvd_pow 2 i
  obtain ⟨y,hy⟩ := Nat.dvd_mul_left_of_dvd v (2^b)
  have l := Nat.le_mul_of_pos_left R p
  have h : 2≤S := by have := z.grande; omega
  have e : S%2=0 := by omega
  have c := Nat.mul_le_mul_left (2^b) u
  rw [Nat.mul_left_comm (2^b) 7,Nat.mul_left_comm (2^b) 11,←s] at c
  have g := Nat.mul_le_mul_left (2^b) (estrecha z)
  rw [Nat.mul_add,Nat.mul_left_comm (2^b) 8,Nat.mul_comm (2^b) 4,
      Nat.mul_left_comm (2^b) 11,←s] at g
  have b1 : 2^b*(2*D+1-R)=3*F+1 := by rw [Nat.mul_sub]; omega
  have o : (2*D+1-R)%2=1 := by omega
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^b) 2] at f
  have i : 2*S≤11*F := by omega
  have alto : 4*F<5*S := by omega
  refine ⟨⟨h,e,?_,i,by omega,?_,by omega,?_,by omega,by omega⟩,alto⟩
  · by_cases no : F=1
    · have x := cuatroFactor o (show 2^b*(2*D+1-R)=4 by omega)
      rw [x] at s
      omega
    · omega
  · intro eq
    have x := imparFactor (show (2^b*(2*D+1-R))%2=1 by omega)
    rw [x,Nat.one_mul] at s f
    have := z.borde (by omega)
    omega
  · intro eq no
    have x := imparFactor (show (2^b*(2*D+1-R))%2=1 by omega)
    rw [x,Nat.one_mul] at s f
    exact z.doble a (by omega) (by omega)

#print axioms zonaPar
end RamaImpar
