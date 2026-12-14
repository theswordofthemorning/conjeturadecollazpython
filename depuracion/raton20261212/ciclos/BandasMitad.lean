/- Vecinos para r log 2 / log 3. Cuando q es impar podemos
   conservar la cota aunque se haya pasado una fracción medianta de q par. -/
import FasesOpuestas
namespace Camaleonas
open Real

theorem vecino_bloques {a b c d n q r : ℕ} (hr : 0<r) (hd : 0<d) (hdet : a*d=b*c+1)
    (hn : n<a+c ∨ (q%2=1 ∧ (b+d)%2=0 ∧ n<2*a+c ∧ n<a+2*c))
    (hp : 0<brechaCiclo (r*n) q) (ha : 0<brechaCiclo (r*a) b)
    (hc : brechaCiclo (r*c) d≤0) : brechaCiclo (r*a) b ≤ brechaCiclo (r*n) q := by
  have h2 : 0<log 2 := Real.log_pos (by norm_num)
  have hi : c*q<d*n := by
    have hq := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) hc
    have ht := mul_pos (Nat.cast_pos (α:=ℝ) |>.mpr hd) hp
    have hz : (c:ℝ)*q*(r*log 2) < (d:ℝ)*n*(r*log 2) := by
      unfold brechaCiclo at ht hq
      push_cast at ht hq
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_right hz (by positivity))
  have hj : a*q≤b*n := by
    by_contra! hg
    obtain ⟨i,h1⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨j,h2'⟩ := Nat.exists_eq_add_of_le hg
    have hl : n=a+c+a*i+c*j := by
      rw [Nat.succ_eq_add_one] at h1 h2'
      linear_combination (norm := ring) a*h1 + c*h2' - n*hdet
    rcases hn with h|⟨hq,he,h3,h4⟩
    · omega
    have heq : i=0 ∧ j=0 := by
      constructor
      · by_contra! h
        have : a*1≤a*i := Nat.mul_le_mul_left a (by omega)
        omega
      · by_contra! h
        have : c*1≤c*j := Nat.mul_le_mul_left c (by omega)
        omega
    rw [heq.1,add_zero,Nat.succ_eq_add_one] at h1
    rw [heq.2,add_zero,Nat.succ_eq_add_one] at h2'
    have : q=b+d := by
      linear_combination (norm := ring) b*h1 + d*h2' - q*hdet
    omega
  have h1 : 1≤ (d:ℝ)*n-c*q := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hi
  have h3 : (a:ℝ)*q-b*n≤0 := sub_nonpos.mpr (by exact_mod_cast hj)
  have hl := mul_le_mul_of_nonneg_right h1 ha.le
  have hu := mul_nonneg_of_nonpos_of_nonpos h3 hc
  have h4 : (a:ℝ)*d=(b:ℝ)*c+1 := by exact_mod_cast hdet
  have he : brechaCiclo (r*n) q =
      ((d:ℝ)*n-c*q)*brechaCiclo (r*a) b+((a:ℝ)*q-b*n)*brechaCiclo (r*c) d := by
    unfold brechaCiclo
    push_cast
    linear_combination -(r*n*log 2-q*log 3)*h4
  rw [he]
  linarith

theorem vecino_mitad {a b c d n q : ℕ} (hd : 0<d) (hdet : a*d=b*c+1)
    (hn : n<a+c ∨ (q%2=1 ∧ (b+d)%2=0 ∧ n<2*a+c ∧ n<a+2*c))
    (hp : 0<brechaCiclo (2*n) q) (ha : 0<brechaCiclo (2*a) b)
    (hc : brechaCiclo (2*c) d≤0) : brechaCiclo (2*a) b ≤ brechaCiclo (2*n) q :=
  vecino_bloques (by decide) hd hdet hn hp ha hc

set_option maxHeartbeats 1800000 in
theorem bandas_mitad (n q : ℕ) (hp : 0<brechaCiclo (2*n) q) :
    (n<2^66 → 2/10^21≤brechaCiclo (2*n) q) ∧
    (n<10^19 → 5/10^20≤brechaCiclo (2*n) q) ∧
    (n<10^19 → (n<7354673373747273033 ∨ q%2=1) → 17/10^20≤brechaCiclo (2*n) q) ∧
    (n<3992395809636468899 → 3/10^19≤brechaCiclo (2*n) q) ∧
    (n<630118245525664765 → 19/10^19≤brechaCiclo (2*n) q) ∧
    (n<418431909043184456 → 35/10^19≤brechaCiclo (2*n) q) := by
  obtain ⟨h1,h2,h3,h4⟩ := bandas_log
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h
    apply le_trans _ (vecino_mitad (a:=61569546308563323633) (b:=77692117359936589403)
      (c:=18071624311605350200) (d:=22803850947114245497) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    apply le_trans _ (vecino_mitad (a:=7354673373747273033) (b:=9280564518593852912)
      (c:=18071624311605350200) (d:=22803850947114245497) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h hq
    apply le_trans _ (vecino_mitad (a:=3992395809636468899) (b:=5037842608667313239)
      (c:=3362277564110804134) (d:=4242721909926539673) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    apply le_trans _ (vecino_mitad (a:=630118245525664765) (b:=795120698740773566)
      (c:=3362277564110804134) (d:=4242721909926539673) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    apply le_trans _ (vecino_mitad (a:=418431909043184456) (b:=528002282518101723)
      (c:=211686336482480309) (d:=267118416222671843) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith
  · intro h
    apply le_trans _ (vecino_mitad (a:=206745572560704147) (b:=260883866295429880)
      (c:=211686336482480309) (d:=267118416222671843) (by decide) (by decide) (by omega) hp ?_ ?_)
    all_goals unfold brechaCiclo; norm_num; linarith

#print axioms vecino_mitad
#print axioms bandas_mitad
end Camaleonas
