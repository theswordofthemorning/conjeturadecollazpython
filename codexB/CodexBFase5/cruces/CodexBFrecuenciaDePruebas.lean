import CodexBDecisionDeLaBanda
import CodexBMediaComun
import Mathlib.Analysis.SpecificLimits.Basic

/- Codex B · Dos decisiones parciales con incertidumbre que se anula
   bastan para obtener la frecuencia natural del criterio ejecutable. -/
namespace CodexBFrecuenciaDePruebas
open Finset Filter Topology
open CodexBCuentaDeLaBanda (unos ley)
open CodexBLectorDeBanda (Test)
open CodexBPeriodicas (cuenta)
open CodexBMediaComun (media todo)
variable {a k K : ℕ} {f : Test} {P Q : ℕ → Prop} {p x : ℝ}
set_option maxHeartbeats 1000000

theorem exacta (g : ley f k a) (n : ℕ) :
    cuenta (fun t=>f t=true) (2^k*n)=a*n := by
  classical
  unfold cuenta
  simp only [card_filter]
  have b : ∀ i (d : Decidable (f i=true)), @ite ℕ (f i=true) d 1 0 = unos f i := by
    intro i d
    by_cases e : f i=true <;> simp [e,unos]
  simp only [b]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := g (2^k*n) 1 (by decide)
    simp only [one_mul] at h
    rw [Nat.mul_succ,sum_range_add,ih,h,Nat.mul_succ]

theorem frecuencia (g : ley f k a) :
    Tendsto (media (fun t=>f t=true)) atTop (𝓝 ((a:ℝ)/2^k)) := by
  apply todo (show 0<(2:ℕ)^k by positivity)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n h
  simp only [media,exacta g,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem excepciones (g : ∀ t, K≤t → Q t → P t) (N : ℕ) :
    media Q N-(K:ℝ)/N≤media P N := by
  classical
  have h : cuenta Q N≤cuenta P N+cuenta (fun t=>t<K) N := by
    apply CodexBDiscrepancia.aproxima
    intro t q
    exact or_iff_not_imp_right.mpr (fun v=>g _ (by omega) q)
  have m : cuenta (fun t=>t<K) N ≤ K := by
    have u : (range N).filter (fun t=>t<K) ⊆ range K :=
      fun _ v=>mem_range.mpr (mem_filter.mp v).2
    unfold cuenta
    convert (card_le_card u).trans (card_range _).le using 3
  have e : (cuenta Q N:ℝ)≤cuenta P N+K := by
    exact_mod_cast h.trans (Nat.add_le_add_left m _)
  unfold media
  rw [sub_le_iff_le_add,←add_div]
  exact div_le_div_of_nonneg_right e (Nat.cast_nonneg _)

theorem inferior (t : Tendsto (media Q) atTop (𝓝 p))
    (g : ∀ i, K≤ i → Q i → P i) (l : x<p) :
    ∀ᶠ N in atTop, x<media P N := by
  have d := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (K:ℝ)
  have h := t.sub d
  rw [sub_zero] at h
  filter_upwards [h.eventually_const_lt l] with N r
  exact r.trans_le (excepciones g N)

theorem suma (P : ℕ → Prop) {N : ℕ} (h : 0<N) :
    media P N+media (fun t=>¬P t) N=1 := by
  classical
  have t := card_filter_add_card_filter_not (s:=range N) P
  rw [card_range] at t
  unfold media cuenta
  rw [←add_div,←Nat.cast_add]
  have u : ∀ d : DecidablePred (fun a=>¬P a),
      #((range N).filter P)+#(@Finset.filter ℕ (fun a=>¬P a) d (range N)) = N := by
    intro d
    convert t using 4
  rw [u,div_self (by positivity)]

theorem cerca {F : ℕ → Test} {b c L : ℕ → ℕ}
    (g : ∀ n, ley (F n) (b n) (c n))
    (q : ∀ n i, L n≤ i → F n i=true → P i)
    (u : Tendsto (fun n=>(c n:ℝ)/2^b n) atTop (𝓝 p))
    (l : x<p) : ∀ᶠ N in atTop, x<media P N := by
  obtain ⟨n,h⟩ := (u.eventually_const_lt l).exists
  exact inferior (frecuencia (g n)) (q n) h

theorem ambos
    (g : ∀ x<p, ∀ᶠ N in atTop, x<media P N)
    (h : ∀ x<1-p, ∀ᶠ N in atTop, x<media (fun t=>¬P t) N) :
    Tendsto (media P) atTop (𝓝 p) := by
  refine tendsto_order.mpr ⟨g,?_⟩
  intro x v
  filter_upwards [h (1-x) (by linarith),eventually_gt_atTop 0] with N t e
  linarith only [t,suma P e]

end CodexBFrecuenciaDePruebas
#print axioms CodexBFrecuenciaDePruebas.frecuencia
#print axioms CodexBFrecuenciaDePruebas.cerca
#print axioms CodexBFrecuenciaDePruebas.ambos
