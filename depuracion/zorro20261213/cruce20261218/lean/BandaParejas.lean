import ParejaFisica

/-!
  La diferencia se evalúa en la fecha binaria de cada entero.
  La suma armónica de todas las excepciones de anchura B cuesta O(1+B).
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple Finset Salidas Auditoria
open scoped Classical
set_option exponentiation.threshold 10000

theorem parcial_fisica (i k : ℕ) :
    (∑ n ∈ range (2^k), costeQ (visible i) n) ≤ ∑ j ∈ range k, peso i j (0,0) (0,1) := by
  induction k with
  | zero => simp [costeQ]
  | succ k ih =>
    have ht : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
    rw [←sum_range_add_sum_Ico _ ht,sum_range_succ]
    exact add_le_add ih (octava k i)

theorem cota_fisica (i n : ℕ) :
    (∑ j ∈ range n, costeQ (visible i) j) ≤ (tasa i:ℝ)*2^5201 := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n:=n)).le)
    (fun _ _ _ => coste_positivo _ _)).trans ((parcial_fisica i n).trans ?_)
  have hp : 0 ≤ v 0 (0,0) := by simp [v]
  have hq : 0 ≤ v 0 (0,1) := by simp [v]
  refine (ocupacion i n hp hq).trans_eq ?_
  simp only [size,v,gap,Nat.dist_self,Nat.cast_zero,Nat.cast_one,mul_zero,sub_zero,
    Real.sqrt_zero,Real.sqrt_one,add_zero,zero_add]
  rw [show (1:ℝ)+1=2 by norm_num,pow_succ (2:ℝ) 5200,mul_assoc]

theorem tasa_suma (B : ℕ) : (∑ i ∈ range (B+1), tasa i) ≤ 1+12*B := by
  rw [sum_range_succ']
  simp only [tasa,Nat.succ_ne_zero,ite_false,ite_true,tarifa,←mul_sum]
  have := fee_sum B
  omega

def cerca (B x : ℕ) : Prop :=
  let k := Nat.log 2 x
  iterar k x ≠ iterar k (x+1) ∧ diferencia k x ≤ B

theorem cota_banda (B n : ℕ) :
    (∑ j ∈ range n, costeQ (cerca B) j) ≤ (1+12*(B:ℝ))*2^5201 := by
  calc
    _ ≤ ∑ j ∈ range n, ∑ i ∈ range (B+1), costeQ (visible i) j := by
      apply sum_le_sum
      intro x _
      dsimp only [costeQ]
      by_cases h : cerca B x
      · let i := diferencia (Nat.log 2 x) x
        have hi : i ∈ range (B+1) := mem_range.mpr (Nat.lt_succ_of_le h.2)
        have hv : visible i x := ⟨h.1,rfl⟩
        have h1 := single_le_sum (f:=fun i => costeQ (visible i) x)
          (fun _ _ => coste_positivo _ _) hi
        simpa only [costeQ,h,hv,ite_true] using h1
      simp only [ite_eq_right h]
      exact sum_nonneg fun _ _ => coste_positivo _ _
    _ ≤ ∑ i ∈ range (B+1), (tasa i:ℝ)*2^5201 := by
      rw [sum_comm]
      exact sum_le_sum (fun i _ => cota_fisica i n)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast tasa_suma B

theorem banda (B : ℕ) : Summable (costeQ (cerca B)) :=
  summable_of_sum_range_le (coste_positivo _) (cota_banda B)

#print axioms parcial_fisica
#print axioms cota_fisica
#print axioms tasa_suma
#print axioms cota_banda
#print axioms banda
end Parejas
