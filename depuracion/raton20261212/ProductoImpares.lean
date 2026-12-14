/- Corrección multiplicativa en cualquier lista de impares distintos mayores que uno. -/
import CriterioCamaleonas
namespace Camaleonas

def factores (a : Nat) : List Nat → Nat
  | [] => 1
  | y::ys => (3*y+a)^6*factores a ys

theorem mismos {xs ys : List Nat} (h : xs.Perm ys) (a : Nat) :
    factores a xs=factores a ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [factores,factores,ih]
  | swap x y l => simp only [factores,Nat.mul_left_comm]
  | trans _ _ ih ik => exact ih.trans ik

theorem correccion (k : Nat) : k*(3*(2*k+1)+1)^6 ≤ (k+1)*(3*(2*k+1))^6 := by
  have h : (k+1)*(3*(2*k+1))^6 = k*(3*(2*k+1)+1)^6 +
    (729+5381*k+15624*k^2+22140*k^3+15120*k^4+3888*k^5) := by grind
  omega

theorem terminos {k y : Nat} (hy : y%2=1) (hk : 2*k+1≤y) :
    k*(3*y+1)^6 ≤ (k+1)*(3*y)^6 := by
  have h := correccion (y/2)
  rw [show 2*(y/2)+1=y by omega] at h
  have hs := Nat.mul_le_mul_left (y/2-k) (Nat.pow_le_pow_left (show 3*y≤3*y+1 by omega) 6)
  conv at h => lhs; lhs; rw [show y/2=k+(y/2-k) by omega]
  conv at h => rhs; lhs; rw [show y/2+1=(k+1)+(y/2-k) by omega]
  rw [Nat.add_mul,Nat.add_mul (k+1)] at h
  omega

theorem ordenada {ys : List Nat} {k : Nat} (ho : ys.Pairwise (· ≤ ·)) (hn : ys.Nodup)
    (hh : ∀ y ∈ ys, y%2=1 ∧ 2*k+1≤y) :
    k*factores 1 ys ≤ (k+ys.length)*factores 0 ys := by
  induction ys generalizing k with
  | nil => simp [factores]
  | cons y ys ih =>
    obtain ⟨hy,hk⟩ := hh y (by simp)
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho
    obtain ⟨hc,hd⟩ := List.nodup_cons.mp hn
    have ht : ∀ z ∈ ys, z%2=1 ∧ 2*(k+1)+1≤z := by
      intro z hz
      obtain ⟨hi,_⟩ := hh z (by simp [hz])
      have := ha z hz
      have : y≠z := by intro he; exact hc (he.symm ▸ hz)
      omega
    have h₁ := Nat.mul_le_mul_right (factores 1 ys) (terminos hy hk)
    have h₂ := Nat.mul_le_mul_left ((3*y)^6) (ih hb hd ht)
    rw [factores,factores,List.length_cons,Nat.add_zero,
        show k+(ys.length+1)=k+1+ys.length by omega]
    apply Nat.le_trans (m:=(k+1)*(3*y)^6*factores 1 ys)
    · rw [←Nat.mul_assoc]
      exact h₁
    · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_zero] using h₂

theorem armonica {ys : List Nat} {k : Nat} (hn : ys.Nodup)
    (hh : ∀ y ∈ ys, y%2=1 ∧ 2*k+1≤y) :
    k*factores 1 ys ≤ (k+ys.length)*factores 0 ys := by
  let le := fun x y : Nat => decide (x≤y)
  have ho : (ys.mergeSort le).Pairwise (· ≤ ·) := by
    have he := List.pairwise_mergeSort (le:=le) (by simp [le]; omega)
      (by simp [le]; omega) ys
    exact he.imp (by simp [le])
  have h := List.mergeSort_perm ys le
  have ht := ordenada (k:=k) ho (h.nodup_iff.mpr hn) (fun y hy => hh y (h.mem_iff.mp hy))
  rwa [mismos h,mismos h,h.length_eq] at ht

#print axioms correccion
#print axioms armonica
end Camaleonas
