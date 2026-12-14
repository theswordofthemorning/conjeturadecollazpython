/- Aproximaciones unilaterales para periodos acotados. Los pares vecinos
   se certifican sólo con su determinante y las cotas de los logaritmos. -/
import BandasLog
import Mathlib.Tactic.LinearCombination
import TramosBajos
namespace Camaleonas
open Real

noncomputable def brechaCiclo (n q : ℕ) : ℝ := n*log 2-q*log 3

theorem vecino_inferior {a b c d n q : ℕ} (hd : 0<d) (hdet : a*d=b*c+1)
    (hn : n<a+c) (hp : 0<brechaCiclo n q) (ha : 0<brechaCiclo a b) (hc : brechaCiclo c d≤0) :
    brechaCiclo a b ≤ brechaCiclo n q := by
  have h2 : 0<log 2 := Real.log_pos (by norm_num)
  have hi : c*q<d*n := by
    have hq := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) hc
    have ht := mul_pos (Nat.cast_pos (α:=ℝ) |>.mpr hd) hp
    have hz : (c:ℝ)*q*log 2 < (d:ℝ)*n*log 2 := by
      unfold brechaCiclo at ht hq
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_right hz h2.le)
  have hj : a*q≤b*n := by
    by_contra! hg
    have h1 := Nat.mul_le_mul_left a hi
    have h3 := Nat.mul_le_mul_left c hg
    have ht : a*(d*n)=b*c*n+n := by rw [←mul_assoc,hdet]; ring
    rw [ht] at h1
    nlinarith
  have h1 : 1≤ (d:ℝ)*n-c*q := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hi
  have h3 : (a:ℝ)*q-b*n≤0 := sub_nonpos.mpr (by exact_mod_cast hj)
  have hl := mul_le_mul_of_nonneg_right h1 ha.le
  have hu := mul_nonneg_of_nonpos_of_nonpos h3 hc
  have h4 : (a:ℝ)*d=(b:ℝ)*c+1 := by exact_mod_cast hdet
  have he : brechaCiclo n q = ((d:ℝ)*n-c*q)*brechaCiclo a b+((a:ℝ)*q-b*n)*brechaCiclo c d := by
    unfold brechaCiclo
    linear_combination -(n*log 2-q*log 3)*h4
  rw [he]
  linarith

set_option maxHeartbeats 1200000 in
theorem bandas_vuelta (n q : ℕ) (hp : 0<brechaCiclo n q) :
    (n<2^65 → 25/10^21≤brechaCiclo n q) ∧
    (n<topeOchenta → 15/10^20≤brechaCiclo n q) ∧
    (n<umbralLargo → 17/10^19≤brechaCiclo n q) := by
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  refine ⟨?_,?_,?_⟩
  · intro h
    apply le_trans _ (vecino_inferior (a:=7354673373747273033) (b:=4640282259296926456)
      (c:=36143248623210700400) (d:=22803850947114245497) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    unfold topeOchenta at h
    apply le_trans _ (vecino_inferior (a:=630118245525664765) (b:=397560349370386783)
      (c:=6724555128221608268) (d:=4242721909926539673) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    unfold umbralLargo at h
    apply le_trans _ (vecino_inferior (a:=206745572560704147) (b:=130441933147714940)
      (c:=423372672964960618) (d:=267118416222671843) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith

#print axioms vecino_inferior
#print axioms bandas_vuelta
end Camaleonas
