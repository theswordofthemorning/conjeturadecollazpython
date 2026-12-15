/- Invertir la coordenada de los bloques. Tras separarse de la
   palabra periódica, los desplazamientos quedan en una región estable. -/
import CosteRacha
import BloquesSalida
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2300000
attribute [local irreducible] iterar peso T

def FueraBloque (d : Nat) : Prop := 11≤d ∧ d≠12 ∧ d≠15 ∧ d≠18 ∧ d≠27

theorem desvioBloque {j m d c : Nat} (fd : FueraBloque d) (hc : c≤peso j m)
    (hz : 3^c ∣ 11*(iterar j m+1)+d) :
    11*3^c≤2^c*3^(j-peso j m)*d := by
  induction j generalizing d c with
  | zero =>
    rw [peso] at hc
    rw [show c=0 by omega]
    simpa [peso] using fd.1
  | succ j ih =>
    rw [(ultimo j m).2] at hc ⊢
    rw [(ultimo j m).1] at hz
    rcases marcha (iterar j m) with ⟨l,e⟩|⟨l,e⟩
    · rw [l,Nat.add_zero (peso j m)] at hc ⊢
      have g : FueraBloque (2*d+11) := by unfold FueraBloque at *; omega
      have t := ih g hc (by
        rw [show 11*(iterar j m+1)+(2*d+11)=2*(11*(T (iterar j m)+1)+d) by omega]
        exact Nat.dvd_mul_left_of_dvd hz _)
      have b := cantidad j m
      rw [show j+1-peso j m=j-peso j m+1 by omega,Nat.pow_succ 3,
          ←Nat.mul_assoc,Nat.mul_assoc _ 3]
      have := fd.1
      exact Nat.le_trans t (Nat.mul_le_mul_left _ (by omega))
    · rw [l] at hc ⊢
      rw [Nat.add_sub_add_right]
      cases c with
      | zero =>
        simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_one]
        exact Nat.le_trans fd.1 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
      | succ c =>
        obtain ⟨z,a⟩ := hz
        rw [Nat.pow_succ',Nat.mul_assoc] at a
        have h : 11*(iterar j m+1)+2*d/3=3^c*(2*z) := by
          rw [Nat.mul_left_comm]; omega
        have g : FueraBloque (2*d/3) := by unfold FueraBloque at *; omega
        have u := Nat.mul_le_mul_left 3 (ih g (by omega : c≤peso j m) ⟨_,h⟩)
        rw [Nat.pow_succ' (m:=3),Nat.pow_succ' (m:=2)]
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans u
          (Nat.le_of_eq (by rw [Nat.mul_left_comm 3,show 3*(2*d/3)=2*d by omega]; ac_rfl)))

#print axioms desvioBloque
end RamaImpar
