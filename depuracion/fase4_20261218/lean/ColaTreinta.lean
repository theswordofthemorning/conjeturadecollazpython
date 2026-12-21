import CuentaTreinta
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/- Cola recíproca. La cuenta se hace en los índices de una trayectoria
   que llega por primera vez. Se trabaja sobre los racionales. -/
namespace ColaTreinta
open Finset Salidas Reinicios Cota PrimeraAfin CuentaTreinta
variable {d n x i : ℕ}

def franja (d x n : ℕ) :=
  (range d).filter (fun i => 32^n ≤ iterar i x ∧ iterar i x<32^(n+1))

def altos (d x n : ℕ) := (range d).filter (fun i => 32^n ≤ iterar i x)
def rec (d x : ℕ) : ℚ := ∑ i∈range d, 1/(iterar i x : ℚ)

theorem una (p : Inicial d x) (n : ℕ) :
    (∑ i∈franja d x n, 1/(iterar i x : ℚ)) ≤ 87*(29/32 : ℚ)^n := by
  have u : franja d x n ⊆ indices d x (n+1) := by
    intro i hi
    obtain ⟨a,_,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,b⟩
  have e : #(franja d x n) ≤ 3*29^(n+1) := (card_le_card u).trans (altura p _)
  have h : (#(franja d x n) : ℚ) ≤ 3*29^(n+1) := by exact_mod_cast e
  calc
    _ ≤ ∑ _i∈franja d x n, 1/(32:ℚ)^n := by
      apply sum_le_sum
      intro i hi
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (mem_filter.mp hi).2.1
    _ = (#(franja d x n):ℚ)*(1/32^n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 3*29^(n+1)*(1/(32:ℚ)^n) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [div_pow,pow_succ];ring

theorem cola (p : Inicial d x) (n k : ℕ)
    (fin : ∀ i<d, iterar i x<32^(n+k)) :
    (∑ i∈altos d x n, 1/(iterar i x : ℚ)) ≤ 928*(29/32 : ℚ)^n := by
  induction k generalizing n with
  | zero =>
    have h : altos d x n=∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact (fin i (mem_range.mp a)).not_ge b
    rw [h,sum_empty]
    positivity
  | succ k ih =>
    have h : altos d x n = franja d x n ∪ altos d x (n+1) := by
      ext i
      have g : (32:ℕ)^n ≤ 32^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [altos,franja,mem_union,mem_filter,mem_range]
      omega
    have u : Disjoint (franja d x n) (altos d x (n+1)) := by
      rw [disjoint_left]
      exact fun _ a b => (mem_filter.mp a).2.2.not_ge (mem_filter.mp b).2
    rw [h,sum_union u]
    apply le_trans (add_le_add (una p n) (ih (n+1) (by rwa [show n+1+k=n+(k+1) by omega])))
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem total (p : Inicial d x) (n : ℕ) (al : ∀ i<d, 32^n ≤ iterar i x) :
    rec d x ≤ 928*(29/32 : ℚ)^n := by
  have h : altos d x n = range d := by
    apply filter_true_of_mem
    exact fun i hi => al i (mem_range.mp hi)
  unfold rec
  rw [←h]
  let k := ∑ i∈range d, iterar i x
  apply cola p n k
  intro i hi
  have u : iterar i x ≤ k := single_le_sum (f:=fun j => iterar j x)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  have z : k<2^k := Nat.lt_two_pow_self
  exact (u.trans_lt z).trans_le ((Nat.pow_le_pow_left (show 2≤32 by decide) k).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem razon (n : ℕ) : (29/32 : ℚ)^n * (1+n/10) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [pow_succ,Nat.cast_succ]
    have a : (0:ℚ) ≤ (29/32 : ℚ)^n := by positivity
    have b : 0 ≤ (29/32 : ℚ)^n * n := by positivity
    linarith only [a,b,h]

theorem pequena (p : Inicial d x) (q : ℕ)
    (al : ∀ i<d, 32^(9280*q) ≤ iterar i x) : (q:ℚ)*rec d x ≤ 1 := by
  have v := mul_le_mul_of_nonneg_left (total p _ al) (Nat.cast_nonneg (α:=ℚ) q)
  have h := razon (9280*q)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  have a : 0 ≤ (29/32 : ℚ)^(9280*q) := by positivity
  linarith only [v,h,a]

end ColaTreinta
#print axioms ColaTreinta.total
#print axioms ColaTreinta.pequena
