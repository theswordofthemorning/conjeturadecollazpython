/- Del peso j−1 a la terna de Rozier y a una cota con pérdida arbitrariamente pequeña. -/
import TresUnos

namespace UnParRozier
open Salidas TresUnos

private theorem sacar {n k a : Nat} (ho : n%2 = 1) (ha : T n+1=2^k*a) :
    ∃ c, n+1 = 2^(k+1)*c ∧ a=3*c := by
  have h : 3*(n+1)=2^(k+1)*a := by
    rw [Nat.pow_succ', Nat.mul_assoc, ← ha]
    unfold T
    simp only [show n % 2 ≠ 0 by omega, ↓reduceIte]
    omega
  have hc : Nat.Coprime (2^(k+1)) 3 :=
    Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
  obtain ⟨c,he⟩ := hc.dvd_of_dvd_mul_left (show 2^(k+1) ∣ 3*(n+1) from ⟨a,h⟩)
  rw [he, Nat.mul_left_comm] at h
  exact ⟨c,he,Nat.mul_left_cancel (Nat.two_pow_pos _) h.symm⟩

private theorem todos {j n : Nat} (h : peso j n = j) : ∃ a, n+1=2^j*a := by
  have hl (t x : Nat) : peso t x ≤ t := by
    induction t generalizing x with
    | zero => exact Nat.le_refl _
    | succ t ih => rw [peso]; have := ih (T x); omega
  induction j generalizing n with
  | zero => exact ⟨n+1,by simp⟩
  | succ j ih =>
    rw [peso] at h
    have := hl j (T n)
    obtain ⟨a,ha⟩ := ih (n:=T n) (by omega)
    obtain ⟨c,hc,_⟩ := sacar (by omega) ha
    exact ⟨c,hc⟩

theorem terna {j n : Nat} (h : peso j n + 1 = j) :
    ∃ k l a b, j=k+l ∧ 0<l ∧ n+1=2^k*a ∧ 3^k*a+1=2^l*b := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [peso] at h
    by_cases he : n%2=0
    · obtain ⟨b,hb⟩ := todos (j:=j) (n:=T n) (by omega)
      refine ⟨0,j+1,n+1,b,by omega,by omega,by simp,?_⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← hb]
      simp only [Nat.pow_zero,Nat.one_mul]
      unfold T
      simp only [he, ↓reduceIte]
      omega
    obtain ⟨k,l,a,b,hj,hl,ha,hb⟩ := ih (n:=T n) (by omega)
    obtain ⟨c,hc,hd⟩ := sacar (by omega) ha
    exact ⟨k+1,l,c,b,by omega,hl,hc,by rw [Nat.pow_succ,Nat.mul_assoc,← hd,hb]⟩

theorem tamanos {n k l a b : Nat} (hn : n < 2^(k+l)) (hl : 0<l)
    (ha : n+1=2^k*a) (hb : 3^k*a+1=2^l*b) :
    0<a ∧ 0<b ∧ a*b ≤ 3^(k+l) := by
  have hp : 0<a := by apply Nat.pos_of_ne_zero; intro hz; simp [show a=0 by omega] at ha
  have hq : 0<b := by apply Nat.pos_of_ne_zero; intro hz; simp [show b=0 by omega] at hb
  rw [Nat.pow_add] at hn
  have hu := Nat.le_of_mul_le_mul_left (show 2^k*a ≤ 2^k*2^l by omega) (Nat.two_pow_pos _)
  have hs : a < 2^l := by
    apply Nat.lt_of_le_of_ne hu
    intro he
    rw [he,Nat.mul_comm (3^k)] at hb
    have ht : 2^l ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr
      (show 2^l ∣ 2^l*3^k+1 from ⟨b,hb⟩)
    have := Nat.le_of_dvd (by decide : 0<1) ht
    have := Nat.pow_le_pow_right (by decide : 0<2) hl
    omega
  have hf := Nat.mul_le_mul_left (3^k) (show a+1 ≤ 2^l by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3^k) (2^l)] at hf
  have := Nat.pow_pos (n:=k) (by decide : 0<3)
  have hb' := Nat.le_of_mul_le_mul_left (show 2^l*b ≤ 2^l*3^k by omega) (Nat.two_pow_pos _)
  rw [Nat.pow_add,Nat.mul_comm a]
  exact ⟨hp,hq,Nat.mul_le_mul hb' (Nat.le_trans hu (Nat.pow_le_pow_left (by decide) _))⟩

#print axioms terna
#print axioms tamanos
end UnParRozier
