/- Al levantar un destino, todo visitante con peso admisible proviene
   de una visita en el representante. Se controla también el orden. -/
import MesetaTerna
namespace RamaImpar
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

theorem umbralVisita (j m t : Nat) :
    3^(peso j m)*t≤iterar j m ↔ 2^j*t≤m := by
  induction j generalizing t with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have u := ih (2*t)
    rw [Nat.mul_left_comm,Nat.mul_left_comm (2^j)] at u
    rw [(ultimo j m).1,(ultimo j m).2,Nat.pow_add,Nat.pow_succ',Nat.mul_assoc 2]
    rcases marcha (iterar j m) with ⟨e,f⟩|⟨e,f⟩
    · rw [e,Nat.pow_zero,Nat.mul_one]
      omega
    · rw [e,Nat.pow_one,Nat.mul_comm _ 3,Nat.mul_assoc 3]
      omega

theorem cocienteVisita (j m : Nat) :
    iterar j m/3^(peso j m)=m/2^j := by
  have b : ∀ t, t≤iterar j m/3^(peso j m) ↔ t≤m/2^j := by
    intro t
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
        Nat.mul_comm t,Nat.mul_comm t,umbralVisita]
  exact Nat.le_antisymm ((b _).mp (Nat.le_refl _)) ((b _).mpr (Nat.le_refl _))

theorem origenVisita {j m y p t : Nat} (u : iterar j m=y+3^p*t) (w : peso j m≤p) :
    ∃ b, iterar j b=y ∧ peso j b=peso j m ∧
      m=b+2^j*3^(p-peso j m)*t := by
  let k := 3^(p-peso j m)*t
  have q : 3^(peso j m)*k=3^p*t := by
    unfold k
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le w]
  have l := (umbralVisita j m k).mp (by omega)
  let b := m-2^j*k
  have e : b+2^j*k=m := by unfold b; omega
  have f := alzar j b k
  rw [e] at f
  have g := f.1
  rw [←f.2,q] at g
  exact ⟨b,by omega,f.2.symm,by rw [Nat.mul_assoc]; exact e.symm⟩

theorem escalaOrden {H j g : Nat} (l : 2^j*3^g<9*2^H) :
    2^j≤8*(9*2^H-2^j*3^g) := by
  let k := min j H
  have d : 2^k ∣ 9*2^H-2^j*3^g := Nat.dvd_sub
    (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (Nat.min_le_right j H)) _)
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (Nat.min_le_left j H)) _)
  have e := Nat.le_of_dvd (show 0<9*2^H-2^j*3^g by omega) d
  have f := Nat.le_mul_of_pos_right (2^j) (Nat.pow_pos (n:=g) (by decide : 0<3))
  have u : j≤k+3 := by
    by_cases a : j≤H
    · unfold k; omega
    · apply Nat.le_of_not_gt
      intro no
      have v := Nat.pow_le_pow_right (n:=2) (by decide) (show H+4≤j by unfold k at no; omega)
      rw [Nat.pow_add] at v
      have := Nat.two_pow_pos H
      omega
  have v := Nat.pow_le_pow_right (n:=2) (by decide) u
  rw [Nat.pow_add 2 k 3] at v
  omega

#print axioms cocienteVisita
#print axioms origenVisita
#print axioms escalaOrden
end RamaImpar
