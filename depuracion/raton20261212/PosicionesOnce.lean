/- Separación de las posiciones de una órbita de R. -/
import RetiroSiete

namespace Retiro
open Banda BloquesTrece Transporte SieteRelojes

theorem orden (k n : Nat) (h : 9^n%2^(k+3)=1) : 2^k ∣ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : 2^(k+3) ∣ 2^(k+1+3) := Nat.pow_dvd_pow _ (by omega)
    have hp : 1<2^(k+3) := by
      rw [Nat.pow_add]
      have : 0<2^k := Nat.pow_pos (by decide)
      omega
    obtain ⟨m,hm⟩ := ih (by rw [← Nat.mod_mod_of_dvd _ hd,h,Nat.mod_eq_of_lt hp])
    by_cases he : m%2=0
    · exact ⟨m/2,by rw [hm,Nat.pow_succ,Nat.mul_assoc,show 2*(m/2)=m by omega]⟩
    have hr : n%2^(k+1)=2^k := by
      rw [hm,Nat.pow_succ,Nat.mul_mod_mul_left,show m%2=1 by omega,Nat.mul_one]
    have ht := periodo 1 n (k+1)
    obtain ⟨a,ha⟩ := giro k
    rw [Nat.mul_one,Nat.mul_one,h,hr,ha,show k+1+3=k+3+1 by omega,Nat.pow_succ 2 (k+3),
        show 1+2^(k+3)*(2*a+1)=(1+2^(k+3))+2^(k+3)*2*a by
          rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at ht
    omega

theorem unicos {k i j w : Nat} (hw : w%2=1) (hi : i<2^k) (hj : j<2^k)
    (he : 9^i*w%2^(k+3)=9^j*w%2^(k+3)) : i=j := by
  suffices paso : ∀ a b, a<b → b<2^k → 9^a*w%2^(k+3)=9^b*w%2^(k+3) → False by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact False.elim (paso _ _ h hj he)
    · exact h
    · exact False.elim (paso _ _ h hi he.symm)
  intro a b hab hb hh
  have hm : 2^(k+3) ∣ (9^a*w)*(9^(b-a)-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    have h1 := Nat.mod_add_div (9^a*w) (2^(k+3))
    have h2 := Nat.mod_add_div (9^b*w) (2^(k+3))
    rw [hh] at h1
    rw [← h2,← h1,Nat.add_sub_add_left,← Nat.mul_sub]
    exact Nat.dvd_mul_right _ _
  have hu : 9^a*w%2=1 := by rw [Nat.mul_mod,Nat.pow_mod,hw]; simp
  obtain ⟨m,hm'⟩ := cancelar_impar _ _ _ hu hm
  have hp : 1≤9^(b-a) := Nat.pow_pos (by decide)
  have hq : 1<2^(k+3) := by rw [Nat.pow_add]; omega
  apply Nat.not_dvd_of_pos_of_lt (n:=b-a) (by omega) (by omega : b-a<2^k)
  apply orden
  rw [show 9^(b-a)=1+2^(k+3)*m by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]

#print axioms orden
#print axioms unicos

def potencia (m : Nat) : Nat → Nat
  | 0 => 1%m
  | n+1 =>
    let r := potencia m ((n+1)/2)
    (r*r*9^((n+1)%2))%m
termination_by n => n

theorem potencia_mod (m n : Nat) : potencia m n=9^n%m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [potencia,Nat.pow_zero]
    | succ n =>
      rw [potencia,ih _ (by omega),Nat.mul_mod (9^((n+1)/2)%m * _) _ m,
          ← Nat.mul_mod (9^((n+1)/2)) (9^((n+1)/2)) m,← Nat.mul_mod,← Nat.pow_add,← Nat.pow_add,
          show (n+1)/2+(n+1)/2+(n+1)%2=n+1 by omega]

def Evita (b h j : Nat) :=
  let z := potencia (2^55) j*(4*b-1)
  j<2^48 ∧ z%2^51=(4*h-1)%2^51 ∧ z%2^55≠(4*h-1)%2^55

instance (b h j : Nat) : Decidable (Evita b h j) := by unfold Evita; infer_instance

theorem fuera {y b h j i : Nat} (hc : Evita b h j) (hb : 0<b) (hh : 0<h)
    (hy : 2^53 ∣ y+b) (hi : i<2^48) : ¬2^53 ∣ destino y i+h := by
  intro hs
  obtain ⟨hj,h1,h2⟩ := hc
  rw [potencia_mod] at h1 h2
  have he : 9^i*(4*b-1)%2^55=(4*h-1)%2^55 := by
    have ha := escala y i
    have hm := congrArg (9^i * ·) (show 4*y+1+(4*b-1)=4*(y+b) by omega)
    rw [Nat.mul_add, ← ha, Nat.mul_left_comm _ 4] at hm
    obtain ⟨t,ht⟩ := hy
    rw [ht,Nat.mul_left_comm _ (2^53)] at hm
    omega
  have hu : 9^j*(4*b-1)%2^55=9^i*(4*b-1)%2^55 → False := by
    intro hj'
    apply h2
    rw [Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod,hj',he]
  have hv : 2^51 ∣ 2^55 := by decide
  have hi' : 9^j*(4*b-1)%2^51=(4*h-1)%2^51 := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hv, ← Nat.mul_mod] at h1
    exact h1
  have he' : 9^i*(4*b-1)%2^51=(4*h-1)%2^51 := by
    rw [← Nat.mod_mod_of_dvd _ hv,he,Nat.mod_mod_of_dvd _ hv]
  have := unicos (k:=48) (w:=4*b-1) (by omega) hj hi (hi'.trans he'.symm)
  apply hu
  rw [this]

#print axioms fuera
end Retiro
