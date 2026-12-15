/- Diferencia máxima a reloj común. La corrección del término lineal
   es a lo sumo una sexta parte de dos elevado al número de pasos. -/
import DosPorCifra
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 1500000

theorem sexto (h x : Nat) :
    ∃ B, 2^h*iterar h x=3^peso h x*x+B ∧ 6*B≤3^peso h x*2^h ∧
      (peso h x=0 → B=0) := by
  induction h with
  | zero => exact ⟨0,by simp [peso,iterar]⟩
  | succ h ih =>
    obtain ⟨B,e,b,z⟩ := ih
    rw [Salidas.sumar,sumaPesos,Nat.pow_succ,iterar,iterar,peso,peso,Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one (iterar h x) with p|p
    · refine ⟨B,?_⟩
      rw [p,Nat.add_zero,Nat.mul_assoc (2^h) 2,show 2*T (iterar h x)=iterar h x by
        unfold T; rw [if_pos p]; omega,←Nat.mul_assoc _ (2^h) 2]
      exact ⟨e,by omega,z⟩
    · refine ⟨3*B+2^h,?_⟩
      rw [p,Nat.pow_succ',Nat.mul_assoc (2^h) 2,show 2*T (iterar h x)=3*iterar h x+1 by
        unfold T; rw [if_neg (by omega)]; omega,Nat.mul_add,Nat.mul_one,
        Nat.mul_left_comm (2^h) 3,e,Nat.mul_assoc 3 _ x,
        ←Nat.mul_assoc _ (2^h) 2,Nat.mul_assoc 3 _ (2^h)]
      refine ⟨by omega,?_,by omega⟩
      by_cases a : peso h x=0
      · rw [a,Nat.pow_zero]
        specialize z a
        omega
      have f := Nat.mul_le_mul_right (2^h)
        (Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤peso h x by omega))
      rw [Nat.pow_one] at f
      omega

theorem dosModTres (h : Nat) : 2^h%3=1 ∨ 2^h%3=2 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ]; omega

theorem distanciaNecesaria {L x d : Nat} (v : ReuneIgual L x (x+d)) :
    6*d<2^L := by
  obtain ⟨b,e,t,_⟩ := sexto L x
  obtain ⟨c,f,_,_⟩ := sexto L (x+d)
  rw [←v.1,←v.2,Nat.mul_add] at f
  have z : 6*d≤2^L := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=3) (n:=peso L x) (by decide))
    rw [Nat.mul_left_comm]
    omega
  have := dosModTres L
  omega

#print axioms sexto
#print axioms distanciaNecesaria
end RamaImpar
