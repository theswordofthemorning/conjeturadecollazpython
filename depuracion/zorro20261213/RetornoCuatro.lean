/- Retornos de las fechas con adelanto estricto. -/
import Init
namespace Franjas.Retorno
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000

def Marca (h p : Nat) :=
  3*2^h < 2*3^p ∧ 8192*3^p < 12393*2^h

theorem siguiente {h p : Nat} (m : Marca h p) :
    Marca (h+84) (p+53) ∨ Marca (h+233) (p+147) ∨ Marca (h+317) (p+200) := by
  simp only [Marca,Nat.pow_add,Nat.mul_comm (3^p) (3^53),
    Nat.mul_comm (3^p) (3^147),Nat.mul_comm (3^p) (3^200),
    Nat.mul_comm (2^h) (2^84),Nat.mul_comm (2^h) (2^233),
    Nat.mul_comm (2^h) (2^317),← Nat.mul_assoc] at *
  omega

theorem anterior {i : Nat} (a : 123≤i) :
    ∃ h p, Marca h p ∧ h+38≤i ∧ i≤h+354 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction k with
  | zero => exact ⟨85,54,by unfold Marca; decide +kernel,by decide,by decide⟩
  | succ k ih =>
    let i := 123+k
    change ∃ h p, Marca h p ∧ h+38≤i+1 ∧ i+1≤h+354
    obtain ⟨h,p,m,b,c⟩ := ih
    by_cases e : i<h+354
    · exact ⟨h,p,m,by omega,by omega⟩
    rcases siguiente m with r|r|r
    · exact ⟨_,_,r,by omega,by omega⟩
    · exact ⟨_,_,r,by omega,by omega⟩
    · exact ⟨_,_,r,by omega,by omega⟩

def fuera (j : Nat) : Bool :=
  let h := 4470+j
  let k := (h-1)*630929753/1000000000+1
  h == 4786 || (2*3^k ≤ 3*2^h && 12393*2^h ≤ 8192*3^(k+1))

set_option maxHeartbeats 400000000 in
theorem criba : (List.range 353).all fuera := by decide +kernel

theorem unica {h p : Nat} (a : 4469<h) (b : h<4823) (m : Marca h p) : h=4786 := by
  have t := List.all_eq_true.mp criba (h-4470) (List.mem_range.mpr (by omega))
  simp only [fuera,show 4470+(h-4470)=h by omega,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  rcases t with t|⟨l,r⟩
  · exact t
  let k := (h-1)*630929753/1000000000+1
  unfold Marca at m
  by_cases e : p≤k
  · have v := Nat.pow_le_pow_right (by decide : 0<3) e
    unfold k at v
    omega
  have v := Nat.pow_le_pow_right (by decide : 0<3) (by omega : k+1≤p)
  unfold k at v
  omega

theorem bordes : Marca 4469 2820 ∧ Marca 4786 3020 ∧
    2^4823 < 3^3043 ∧ 16*3^3043 < 17*2^4823 := by unfold Marca; decide +kernel

#print axioms siguiente
#print axioms anterior
#print axioms unica
#print axioms bordes
end Franjas.Retorno
