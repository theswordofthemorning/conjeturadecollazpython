/- Hay longitudes arbitrariamente grandes con separación uniforme de las fases. -/
import AjustesEntrada

namespace Extensiones

noncomputable def errorFase (d k : ℕ) := |(d:ℝ)*Real.log 2-(k:ℝ)*Real.log 3|

theorem error_positivo {d : ℕ} (hd : 0<d) (k : ℕ) : 0<errorFase d k :=
  abs_pos.mpr (sub_ne_zero.mpr (log_distintos hd k))

theorem hasta_fijo (H : ℕ) :
    ∃ e : ℝ, 0<e ∧ ∀ d k : ℕ, 0<d → d≤H → k≤d → e≤errorFase d k := by
  induction H with
  | zero => exact ⟨1,one_pos,by intros; omega⟩
  | succ H ih =>
    obtain ⟨e,he,hh⟩ := ih
    obtain ⟨f,hf,hg⟩ := minimo_log (by omega : 0<H+1) (H+1)
    refine ⟨min e f,lt_min he hf,?_⟩
    intro d k hd hl hk
    by_cases hu : d≤H
    · exact le_trans (min_le_left _ _) (hh d k hd hu hk)
    rw [show d=H+1 by omega] at hk ⊢
    exact le_trans (min_le_right _ _) (hg k hk)

theorem determinante {Q p d k : ℕ} (hd : 0<d) (hl : d<Q)
    (he : errorFase Q p<errorFase d k) :
    Real.log 3 ≤ (2*(Q:ℝ))*errorFase d k := by
  have hg : (d:ℝ)<Q := by exact_mod_cast hl
  have hp : 0<(d:ℝ) := by exact_mod_cast hd
  have hu : 0<Real.log 3 := Real.log_pos (by norm_num)
  let x := (d:ℝ)*Real.log 2-(k:ℝ)*Real.log 3
  let y := (Q:ℝ)*Real.log 2-(p:ℝ)*Real.log 3
  have ha : (Q:ℝ)*x-(d:ℝ)*y=((d:ℝ)*p-(Q:ℝ)*k)*Real.log 3 := by
    unfold x y
    ring
  have hx : 0 < |x| := error_positivo hd k
  have hh : |y| < |x| := he
  have hv : (d:ℝ)*|y|<(Q:ℝ)*|x| :=
    (mul_lt_mul_of_pos_left hh hp).trans (mul_lt_mul_of_pos_right hg hx)
  have ht : 1 ≤ |(d:ℝ)*p-(Q:ℝ)*k| := by
    rcases Nat.lt_trichotomy (d*p) (Q*k) with h|h|h
    · have : (d:ℝ)*p+1≤(Q:ℝ)*k := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (d:ℝ)*p=(Q:ℝ)*k := by exact_mod_cast h
      rw [this,sub_self,zero_mul] at ha
      have hs := congrArg (fun w : ℝ => |w|) (sub_eq_zero.mp ha)
      simp only [abs_mul,abs_of_nonneg hp.le,abs_of_nonneg (hp.trans hg).le] at hs
      exact False.elim (hv.ne hs.symm)
    have : (Q:ℝ)*k+1≤(d:ℝ)*p := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  have hb := abs_sub (Q*x) (d*y)
  rw [ha,abs_mul,abs_of_nonneg hu.le,abs_mul,abs_mul (d:ℝ),abs_of_nonneg hp.le,
    abs_of_nonneg (hp.trans hg).le] at hb
  change Real.log 3 ≤ (2*(Q:ℝ))*|x|
  linarith only [hb,hv,mul_le_mul_of_nonneg_right ht hu.le]

theorem longitudes (H : ℕ) :
    ∃ Q, H<Q ∧ Apartados Q (Real.log 3/(2*Q)) := by
  classical
  obtain ⟨e,he,hg⟩ := hasta_fijo H
  have hp : 0<Real.log 3 := Real.log_pos (by norm_num)
  by_cases h : ∃ d : ℕ, 0<d ∧ ∃ k : ℕ, k≤d ∧ errorFase d k<e
  · let Q := Nat.find h
    obtain ⟨hq,p,hp1,he1⟩ := Nat.find_spec h
    have hQ : 0<Q := hq
    refine ⟨Q,?_,by positivity,?_⟩
    · by_contra hn
      exact he1.not_ge (hg Q p hQ (by omega) hp1)
    intro d hd hl k hk
    have hr : e≤errorFase d k :=
      le_of_not_gt (fun ht => Nat.find_min h hl ⟨hd,k,hk,ht⟩)
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Q)).mpr
    rw [mul_comm]
    exact determinante hd hl (he1.trans_le hr)
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log 3/e)
  let Q := H+n+1
  have hu : H<Q := by unfold Q; omega
  have hq : 0<Q := by omega
  refine ⟨Q,hu,by positivity,?_⟩
  intro d hd _ k hk
  have hr : e≤errorFase d k := le_of_not_gt (fun ht => h ⟨d,hd,k,hk,ht⟩)
  apply le_trans _ hr
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Q)).mpr
  have hv : (n:ℝ)≤2*Q := by exact_mod_cast (by unfold Q; omega : n≤2*Q)
  rw [mul_comm]
  exact ((div_lt_iff₀ he).mp hn).le.trans (mul_le_mul_of_nonneg_right hv he.le)

end Extensiones

#print axioms Extensiones.determinante
#print axioms Extensiones.longitudes
