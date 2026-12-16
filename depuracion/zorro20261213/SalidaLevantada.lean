/- Un contacto común a dos órbitas de pesos separados por dos
   se desplaza conservando la desigualdad estricta de los índices. -/
import InversaHuellas
namespace SalidaLevantada
open Salidas TresUnos EntradaDirecta HuellaPrefijo InduccionVecinas InduccionTresClases

theorem paso {k m i : Nat} (l : m<k)
    (e : iterar i (9*k+2)=iterar i (81*k+20))
    (p : peso i (9*k+2)=peso i (81*k+20)+2)
    (v : RaicesGrafo.Lado m (iterar i (9*k+2))) (t : Nat) :
    ∃ r, r<k+2^i*t ∧ RaicesGrafo.Lado r (iterar i (9*(k+2^i*t)+2)) ∧
      iterar i (9*(k+2^i*t)+2)=iterar i (81*(k+2^i*t)+20) := by
  rw [show 9*(k+2^i*t)+2=9*k+2+2^i*(9*t) by rw [Nat.mul_left_comm (2^i)]; omega,
      show 81*(k+2^i*t)+20=81*k+20+2^i*(81*t) by rw [Nat.mul_left_comm (2^i)]; omega,
      trasladar,trasladar]
  have z : iterar i (9*k+2)+3^peso i (9*k+2)*(9*t)=
      iterar i (81*k+20)+3^peso i (81*k+20)*(81*t) := by
    rw [e,p,Nat.pow_add,Nat.mul_assoc,show 3^2*(9*t)=81*t by omega]
  rcases v with h|h
  · have a := techo i (9*k+2)
    have u : 3^peso i (9*k+2)<2^i := Nat.lt_of_mul_lt_mul_right
      (Nat.lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))))
    refine ⟨m+3^peso i (9*k+2)*t,Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right t (Nat.le_of_lt u)),
      Or.inl ?_,z⟩
    rw [h,Nat.mul_left_comm _ 9 t];omega
  rw [e] at h
  have a := techo i (81*k+20)
  have u : 3^peso i (81*k+20)<2^i := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))))
  refine ⟨m+3^peso i (81*k+20)*t,Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right t (Nat.le_of_lt u)),
    Or.inr ?_,z⟩
  rw [z,h,Nat.mul_left_comm _ 81 t];omega

#print axioms paso
end SalidaLevantada
