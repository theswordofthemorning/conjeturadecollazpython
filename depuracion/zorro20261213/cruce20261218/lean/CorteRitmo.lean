import Ritmo

/-!
  Un prefijo de longitud binaria permite escoger otro récord cuya altura
  ha perdido al menos una décima parte de sus bits. Los presupuestos se
  suman sobre las longitudes que de verdad quedan.
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve
open scoped Classical
noncomputable section
variable {h x z n t i d : ℕ}

abbrev rango := Nat.log 2

def radio (h n : ℕ) := Real.sqrt (((h:ℝ)+1)*n)
def limite (h n : ℕ) := 200*radio h n + 2000000000*((h:ℝ)+1)

def Limpio (h x : ℕ) :=
  ∀ i, Recordar x i → 10000 ≤ advance x i →
    Fine h 0 (rango (advance x i)) (advance x i)

theorem radio_pos (h n : ℕ) : 0 ≤ radio h n := Real.sqrt_nonneg _

theorem radio_uno (h : ℕ) (hn : 0<n) : 1 ≤ radio h n := by
  apply Real.one_le_sqrt.mpr
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  nlinarith

theorem ancho (h n : ℕ) : width h 0 n = 8*radio h n := by
  rw [width,CollatzLocal.Curve.slope,radio,Real.sqrt_mul (by positivity)]
  simp [mul_assoc]

theorem bloque (hx : 0<x) (hn : 0<rango x) (hu : Fine h 0 (rango x) x) (hi : i ≤ rango x) :
    Accurate x i (9*radio h (rango x)) := by
  have hu' := hu i hi
  rw [ancho,offset] at hu'
  have ht : 2^i ≤ x := (Nat.pow_le_pow_right (by decide) hi).trans
    (Nat.pow_log_le_self _ hx.ne')
  obtain ⟨hl,hk⟩ := height_eq hx ht
  have hv : |((oddCount x i:ℝ)-i/2)*Real.log 3| ≤ 8*radio h (rango x) := by
    rw [abs_mul,abs_of_nonneg (by linarith only [Real.log_three_gt_d9] : 0≤Real.log 3)]
    refine (mul_le_mul_of_nonneg_left (by linarith only [Real.log_three_lt_d9] :
      Real.log 3 ≤ 2) (abs_nonneg _)).trans ?_
    conv_lhs => rhs; rw [← abs_of_pos (by norm_num : (0:ℝ)<2)]
    rwa [←abs_mul,show ((oddCount x i:ℝ)-i/2)*2=2*oddCount x i-i by ring]
  exact ⟨abs_le.mpr (by constructor <;> linarith only [hl,hk,abs_le.mp hv,radio_uno h hn]),
    hu'.trans (by linarith only [radio_pos h (rango x)])⟩

theorem corte (x n : ℕ) :
    ∃ d ≤ n, Recordar x d ∧
      149 * oddCount x d + 94 * n ≤ 149 * oddCount x n + 94 * d := by
  let f i := 149*oddCount x i+94*(n-i)
  have hn : n ∈ range (n+1) := mem_range.mpr (by omega)
  obtain ⟨d,hd,he⟩ := exists_min_image _ f ⟨_,hn⟩
  have := mem_range.mp hd
  refine ⟨d,by omega,?_,?_⟩
  · intro i hi
    have hu := he i (mem_range.mpr (by omega))
    unfold f at hu
    omega
  have hu := he n hn
  unfold f at hu
  omega

theorem rebasa (hz : ¬Sigue z) : ∃ d, 0<d ∧ d ≤ rango z ∧ Recordar z d := by
  unfold Sigue Above at hz
  push Not at hz
  obtain ⟨j,hj,hl,h⟩ := hz
  let A := (Icc 1 j).filter (fun i => 149*oddCount z i ≤ 94*i)
  have he : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,le_rfl⟩,h⟩⟩
  let d := A.min' he
  obtain ⟨ha,hb⟩ := mem_filter.mp (min'_mem A he)
  obtain ⟨hd,hu⟩ := mem_Icc.mp ha
  refine ⟨d,hd,hu.trans hl,?_⟩
  intro i hi
  change i ≤ A.min' he at hi
  by_cases hh : i = A.min' he
  · rw [hh]
  by_cases hh' : 149*oddCount z i ≤ 94*i
  · rcases Nat.eq_zero_or_pos i with rfl|hp
    · simpa [oddCount] using hb
    have hh'' : i ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hi.trans hu⟩,hh'⟩
    exact (hh (le_antisymm hi (min'_le A _ hh''))).elim
  change 149 * oddCount z (A.min' he) + _ ≤ _ + 94 * A.min' he
  omega

theorem pequeno (hl : 65536*(h+1) ≤ n) : 32*width h 0 n ≤ n := by
  rw [ancho,radio,←mul_assoc]
  have hu : 65536*((h:ℝ)+1) ≤ n := by exact_mod_cast hl
  have hv := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) n)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [hv]

theorem contraccion (ho : 65536*(h+1) ≤ rango x)
    (hf : Fine h 0 (rango x) x) :
    ∃ d, 0 < d ∧ d ≤ rango x ∧ Recordar x d ∧
      (10000 ≤ advance x d → 10*rango (advance x d) ≤ 9*rango x) := by
  obtain ⟨d,hd,hl,hc⟩ := corte x (rango x)
  have hi (i : ℕ) (hi : i ≤ rango x) :
      64*oddCount x i ≤ 32*i + rango x ∧ 32*i ≤ 64*oddCount x i+rango x := by
    have hu := abs_le.mp (hf i hi)
    unfold offset at hu
    have he := pequeno ho
    exact_mod_cast (show 64*(oddCount x i:ℝ) ≤ 32*i+(rango x:ℝ) ∧
      32*(i:ℝ) ≤ 64*oddCount x i+(rango x:ℝ) by constructor <;> linarith only [hu,he])
  have hv := hi d hd
  have hw := hi (rango x) le_rfl
  refine ⟨d,by omega,hd,hl,fun hy => ?_⟩
  have hr : 2^(rango (advance x d)-1)+5000 ≤ advance x d := by
    by_cases h : rango (advance x d)=0
    · simp [h]; omega
    have := Nat.pow_log_le_self 2 (show advance x d≠0 by omega)
    change 2^rango (advance x d) ≤ advance x d at this
    rw [show rango (advance x d)=rango (advance x d)-1+1 by omega,pow_succ] at this
    omega
  have ht := reloj (Nat.lt_pow_succ_log_self (by decide : 1<2) x) hr hl
  change 200*((rango (advance x d)-1)+d) ≤ 317*oddCount x d + 200*(rango x+1) at ht
  omega

end
#print axioms radio_uno
#print axioms ancho
#print axioms bloque
#print axioms corte
#print axioms rebasa
#print axioms pequeno
#print axioms contraccion
end Ritmo
