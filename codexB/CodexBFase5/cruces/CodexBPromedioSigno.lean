import CodexBFronteraProgresion
import CodexBReparte
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/- Codex B · Una diferencia de coste armónico finito desaparece
   al tomar promedios. Las progresiones se reúnen por columnas. -/
namespace CodexBPromedioSigno
open Auditoria Auditoria.Arbol CodexBPliegue CodexBFronteraProgresion
open CodexBReparte Finset Filter Topology
noncomputable section
variable {f g : ℕ → ℝ} {a b : ℕ}

def media (f : ℕ → ℝ) (N : ℕ) := acum f N/(N:ℝ)

theorem telescopio (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (i+1:ℝ)*u i = n*acum u n-∑ i ∈ range n, acum u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ _ n,ih,
      show acum u (n+1)=acum u n+u n by rw [acum,sum_range_succ];rfl]
    push_cast
    ring

theorem kronecker (s : Casi f g) :
    Tendsto (fun n=>media f n-media g n) atTop (𝓝 0) := by
  let u := fun i=>(f i-g i)/((i:ℝ)+1)
  have t : Summable u := by
    apply Summable.of_norm
    unfold Casi at s
    apply s.congr
    intro i
    unfold u
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<(i:ℝ)+1)]
  have p : Tendsto (acum u) atTop (𝓝 (∑' i, u i)) := t.hasSum.tendsto_sum_nat
  have e := p.sub p.cesaro
  rw [sub_self] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop 1] with n v
  have l : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have q : acum f n-acum g n=(n:ℝ)*acum u n-∑ i ∈ range n, acum u i := by
    rw [←telescopio]
    unfold acum
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun i _=>(mul_div_cancel₀ _ (by positivity : (i:ℝ)+1≠0)).symm
  dsimp only [media]
  rw [←sub_div,q]
  field_simp

theorem junta (p : 0<a) (c : Cambios f) (h : Casi (fun n=>f (a*n)) g) :
    Tendsto (fun n=>media f (a*n)-media g n) atTop (𝓝 0) := by
  have t (r : ℕ) : Casi (fun n=>f (r+a*n)) g := by
    rw [show (fun n=>f (r+a*n))=(fun n=>f (a*n+r)) by funext i;rw [add_comm]]
    simpa only [add_zero] using (Casi.cadena (corre c p r 0)
      (show Casi (fun n=>f (a*n+0)) g by simpa using h))
  have s : Tendsto (fun n=>∑ r ∈ range a, (media (fun i=>f (r+a*i)) n-media g n))
      atTop (𝓝 (∑ _r ∈ range a, (0:ℝ))) :=
    tendsto_finsetSum _ (fun r _=>kronecker (t r))
  have q := s.div_const (a:ℝ)
  simp only [sum_const_zero,zero_div] at q
  apply q.congr'
  filter_upwards [eventually_ge_atTop 1] with n v
  have k : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have l : (a:ℝ)≠0 := by exact_mod_cast p.ne'
  dsimp only [media,acum]
  rw [sum_sub_distrib,←Finset.sum_div,sum_const,card_range,nsmul_eq_mul,columnas a n f]
  push_cast
  field_simp

theorem diferencia (l : ∀ i, |f i|≤1) (v : 0<a) (e : a≤b) :
    |media f b-media f a|≤2*((b:ℝ)-a)/a := by
  have p : 0<(a:ℝ) := by exact_mod_cast v
  have q : (a:ℝ)≤b := by exact_mod_cast e
  have h : 0<(b:ℝ) := p.trans_le q
  have u (s : Finset ℕ) : |∑ i ∈ s, f i|≤(#s:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 (fun i _=>l i)).trans_eq (by simp))
  have t : |acum f b-acum f a|≤(b:ℝ)-a := by
    rw [←trozo,trozo_suma f e]
    simpa only [Nat.card_Ico,Nat.cast_sub e] using u (Ico a b)
  have g : |acum f a|≤(a:ℝ) := by simpa [acum] using u (range a)
  unfold media
  calc
    _ = |((a:ℝ)*(acum f b-acum f a)-((b:ℝ)-a)*acum f a)/(b*a:ℝ)| := by
      congr 1;field_simp;ring
    _ ≤ (a*((b:ℝ)-a)+((b:ℝ)-a)*a)/(b*a:ℝ) := by
      rw [abs_div,abs_of_pos (mul_pos h p)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos p,abs_of_nonneg (sub_nonneg.mpr q)]
      exact add_le_add (mul_le_mul_of_nonneg_left t p.le)
        (mul_le_mul_of_nonneg_left g (sub_nonneg.mpr q))
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) p]
      nlinarith only [mul_nonneg (sq_nonneg ((b:ℝ)-a)) p.le]

end
end CodexBPromedioSigno
#print axioms CodexBPromedioSigno.kronecker
#print axioms CodexBPromedioSigno.junta
#print axioms CodexBPromedioSigno.diferencia
