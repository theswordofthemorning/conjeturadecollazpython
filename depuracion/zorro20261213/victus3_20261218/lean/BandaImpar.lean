import RachaInversa

/-! Levantar una racha impar y fijar el resto de salida. -/
namespace BandaImpar
open Salidas Reinicios FechaImpar
set_option maxHeartbeats 7000000

variable {a l x z : Nat}

def Todo (l x z : Nat) := 2^l*(z+1)=3^l*(x+1)

theorem impar (i : Nat) : 3^i%2=1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

theorem sigue (e : Todo l x z) : iterar l x=z ∧ peso l x=l := by
  unfold Todo at e
  induction l generalizing x with
  | zero => simp [iterar,peso] at *; omega
  | succ l ih =>
    rw [Nat.pow_succ,Nat.pow_succ] at e
    have h : x%2=1 := by
      have u : (3^l*3*(x+1))%2=0 := by
        rw [← e,Nat.mul_right_comm (2^l) 2]
        omega
      rw [← Nat.pow_succ, Nat.mul_mod,impar,Nat.one_mul] at u
      omega
    have r : 2*(T x+1)=3*(x+1) := by unfold T; rw [if_neg (by omega)]; omega
    have d : 2^l*(z+1)=3^l*(T x+1) := by
      rw [Nat.mul_right_comm (2^l) 2,Nat.mul_assoc (3^l),← r,Nat.mul_left_comm (3^l) 2] at e
      omega
    rw [iterar,peso,h,(ih d).1,(ih d).2,Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

theorem avanza (e : Todo l x z) (i : z%2=1) : Todo (l+1) x (T z) := by
  have r : 2*(T z+1)=3*(z+1) := by unfold T; rw [if_neg (by omega)]; omega
  unfold Todo at *
  rw [Nat.pow_succ,Nat.mul_assoc,r,Nat.mul_left_comm (2^l) 3,e,Nat.pow_succ]
  ac_rfl

theorem derecha (e : Todo l x z) : Todo l (3*x+2) (3*z+2) := by
  unfold Todo at *
  rw [show 3*z+2+1=3*(z+1) by omega,show 3*x+2+1=3*(x+1) by omega,
      Nat.mul_left_comm (2^l) 3,Nat.mul_left_comm (3^l) 3,e]

theorem alzar {w : Nat} (e : Todo l (a+3^w*x) z) (v : Nat) :
    Todo l (a+3^w*(x+2^l*v)) (z+3^(l+w)*v) := by
  unfold Todo at *
  rw [show z+3^(l+w)*v+1=z+1+3^(l+w)*v by omega,
      show a+3^w*(x+2^l*v)+1=(a+3^w*x+1)+3^w*(2^l*v) by rw [Nat.mul_add]; omega,
      Nat.mul_add (2^l),Nat.mul_add (3^l),e,Nat.pow_add 3]
  congr 1
  ac_rfl

theorem primera (a l w : Nat) : ∃ k z, k<2^l ∧ Todo l (a+3^w*k) z := by
  induction l with
  | zero => exact ⟨0,a,by decide,by simp [Todo]⟩
  | succ l ih =>
    obtain ⟨k,z,c,e⟩ := ih
    have f := impar (l+w)
    rcases Nat.mod_two_eq_zero_or_one z with i|i
    · exact ⟨k+2^l*1,_,by rw [Nat.pow_succ]; omega, avanza (alzar e 1) (by omega)⟩
    exact ⟨k,_,by rw [Nat.pow_succ]; omega, avanza e i⟩

theorem salida_potencia (a l w : Nat) :
    ∃ k, k<2^(l+2) ∧ ∀ v, ∃ z, Todo l (a+3^w*(k+2^(l+2)*v)) z ∧ z%4=2 := by
  obtain ⟨k,z,c,e⟩ := primera a l w
  have f := impar (l+w)
  obtain ⟨b,hb,hz⟩ : ∃ b, b<4 ∧ (z+3^(l+w)*b)%4=2 := by
    by_cases p : z%4=2
    · exact ⟨0,by decide,by omega⟩
    by_cases q : (z+3^(l+w))%4=2
    · exact ⟨1,by decide,by omega⟩
    by_cases t : z%4=0
    · exact ⟨2,by decide,by omega⟩
    exact ⟨3,by decide,by omega⟩
  refine ⟨k+2^l*b,?_,?_⟩
  · have v := Nat.mul_le_mul_left (2^l) (show b≤3 by omega)
    rw [Nat.pow_add]
    omega
  intro v
  have r := alzar e (b+4*v)
  rw [Nat.mul_add (2^l),← Nat.add_assoc k, ←Nat.mul_assoc (2^l) 4] at r
  rw [Nat.pow_add]
  refine ⟨_,r,?_⟩
  rw [Nat.mul_add, Nat.mul_left_comm (3^_) 4]
  omega

theorem salida (a l : Nat) :
    ∃ k, k<2^(l+2) ∧ ∀ v, ∃ z, Todo l (a+3^33*(k+2^(l+2)*v)) z ∧ z%4=2 :=
  salida_potencia a l 33

end BandaImpar
#print axioms BandaImpar.sigue
#print axioms BandaImpar.salida
