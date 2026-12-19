import Valuaciones

/-!
  Valor del reloj en los dos tipos de diferencia.
  Una diferencia impar en espera tiene crédito exactamente dos.
-/
namespace TresPistas
open Fuse Fuse.Linear

theorem nueve (j : ℕ) : (3:ℕ)^(2*j)%8 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]; decide

theorem tres (j : ℕ) : (3:ℕ)^(2*j+1)%8=3 := by
  rw [pow_succ,Nat.mul_mod,nueve]

theorem reloj_impar (j : ℕ) (d : ℤ) :
    hld (2*j+1) d = if d%2=0 then 2 else 0 := by
  have e := tres j
  have aux (x : ℕ) (hx : x%8=3) : (x-1)%2=0 ∧ (x-1)/2%2≠0 := by omega
  have ⟨a,b⟩ := aux _ e
  simp only [hld,Nat.succ_ne_zero,ite_false,fee]
  rw [Nat.add_comm 4,show padicValNat 2 (2*j+1)+4=padicValNat 2 (2*j+1)+2+1+1 by omega]
  rw [holdCredit,ite_eq_left a,holdCredit,ite_eq_right b]

theorem credito_corto (a t : ℕ) (d : ℤ) {u : ℕ} (ha : 2^(u+1) ∣ a)
    (ht : u<t) (hd : d%(2^(u+1):ℤ)≠0) :
    holdCredit t a d ≤ u := by
  induction u generalizing a d t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      have he : a%2=0 := Nat.mod_eq_zero_of_dvd ha
      change d%2≠0 at hd
      rw [holdCredit,ite_eq_left he,ite_eq_right hd]
  | succ u ih =>
    obtain ⟨b,hb⟩ := ha
    rw [pow_succ',mul_assoc] at hb
    have he : a%2=0 := by omega
    cases t with
    | zero => omega
    | succ t =>
      rw [holdCredit,ite_eq_left he]
      split
      · rename_i hi
        apply Nat.succ_le_succ
        refine ih (a/2) t (d/2) ⟨b,by omega⟩ (by omega) ?_
        intro hh
        apply hd
        rw [pow_succ']
        obtain ⟨m,hm⟩ := Int.dvd_of_emod_eq_zero hh
        apply Int.emod_eq_zero_of_dvd
        exact ⟨m,by rw [mul_assoc,←hm]; omega⟩
      · exact Nat.zero_le _

theorem corto_par (j : ℕ) (d : ℤ) {u : ℕ} (hu : u ≤ 3)
    (ha : 2^(u+1) ∣ 3^(2*j)-1) (hd : d%(2^(u+1):ℤ)≠0) :
    hld (2*j) d ≤ u := by
  unfold hld
  split
  · exact Nat.zero_le _
  exact credito_corto _ _ _ ha (by unfold fee; omega) hd

theorem resto16 (j : ℕ) : (3:ℕ)^(2*j)%16=1 ∨ (3:ℕ)^(2*j)%16=9 := by
  have := nueve j
  omega

#print axioms nueve
#print axioms tres
#print axioms reloj_impar
#print axioms credito_corto
#print axioms corto_par
end TresPistas
