import CorteRitmo

/-!
  La desviación se controla en cada fecha anterior a un récord, y también
  en la fracción de camino que lleva del último récord alto a un punto bajo.
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve
open scoped Classical
variable {h x z n m t i d : ℕ}

theorem Limpio.sigue (hf : Limpio h x) (hd : Recordar x d) :
    Limpio h (advance x d) := by
  intro i hi hz
  rw [←Slide.add] at hz ⊢
  exact hf _ (Record.extend hd hi) hz

theorem inicial (hf : Limpio h x) (hx : 10000≤x) : Fine h 0 (rango x) x :=
  hf 0 (low_zero _ _ _) hx

theorem resta (h : ℕ) (hn : 10*m ≤ 9*n) :
    9*radio h n + limite h m ≤ limite h n := by
  have hi : (10:ℝ)*m ≤ 9*n := by exact_mod_cast hn
  have hu : 20*radio h m ≤ 19*radio h n := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (radio_pos h n))
    rw [mul_pow,mul_pow,radio,radio,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ)≤(h:ℝ)+1),
      show (0:ℝ)≤((h:ℝ)+1)*n by positivity]
  unfold limite
  linarith only [hu,radio_pos h n]

theorem local_simple (h n : ℕ) : 9*radio h n ≤ limite h n := by
  unfold limite
  linarith only [radio_pos h n,Nat.cast_nonneg (α:=ℝ) h]

theorem perfil (hf : Limpio h x) (ht : Recordar x t) (hz : 15000 ≤ advance x t) :
    ∀ i ≤ t, Accurate x i (limite h (rango x)) := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have hx : 10000 ≤ x := by have := proyeccion ht; omega
    have hn : 0 < rango x := Nat.le_log_of_pow_le (by decide) (by omega : 2^1 ≤ x)
    have hb := inicial hf hx
    intro i hi
    by_cases hl : 65536*(h+1) ≤ rango x
    · by_cases hc : i ≤ rango x
      · exact (bloque (by omega) hn hb hc).loosen (local_simple _ _)
      obtain ⟨d,hd,hdn,he,hc'⟩ := contraccion hl hb
      have hj : d ≤ t := by omega
      have hh := ht.suffix hj
      have eq : advance (advance x d) (t-d)=advance x t := by rw [←Slide.add,Nat.add_sub_of_le hj]
      have hy : 10000 ≤ advance x d := by
        have hu := proyeccion hh
        rw [eq] at hu
        omega
      have h1 := bloque (by omega) hn hb hdn
      have h2 := ih (t-d) (by omega) (hf.sigue he) hh (by rwa [eq]) (i-d) (by omega)
      have h3 := h1.concat h2
      rw [Nat.add_sub_of_le (by omega : d ≤ i)] at h3
      exact h3.loosen (resta _ (hc' hy))
    have hu := hasta (Nat.lt_pow_succ_log_self (by decide : 1<2) x) (by omega) ht
    have hc : 2*(i:ℝ) ≤ 2000000000*((h:ℝ)+1) := by
      change t ≤ 14900*(rango x+1) at hu
      exact_mod_cast (by omega : 2*i ≤ 2000000000*(h+1))
    exact (short_accuracy (by omega : 0<x) i).loosen
      (hc.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (radio_pos _ _))))

def Despejado (m x : ℕ) :=
  ∀ t, Recordar x t → 2^m ≤ advance x t → ¬ Sigue (advance x t)

theorem tramo_final (hf : Limpio h x) (ht : Recordar x t)
    (hz : 15000 ≤ advance x t) (hd : d ≤ rango (advance x t)) :
    ∀ i ≤ t+d, Accurate x i (2*limite h (rango x)) := by
  have hl := perfil hf ht hz
  have hp : 0 ≤ limite h (rango x) :=
    (mul_nonneg (by norm_num) (radio_pos _ _)).trans (local_simple _ _)
  intro i hi
  rcases le_or_gt i t with he|he
  · exact (hl i he).loosen (by linarith)
  have hx : 10000≤x := by have := proyeccion ht; omega
  have hy := hf t ht (by omega)
  have hn : 0 < rango (advance x t) := Nat.le_log_of_pow_le (by decide)
    (by omega : 2^1 ≤ advance x t)
  have hu : rango (advance x t) ≤ 2*rango x := by
    have ha : 0 < rango x := Nat.le_log_of_pow_le (by decide) (by omega : 2^1 ≤ x)
    have hb := Nat.lt_pow_succ_log_self (by decide : 1<2) x
    have hc := proyeccion ht
    have he' : advance x t < 2^(rango x+2) := by
      change x < 2^(rango x+1) at hb
      rw [pow_succ]
      omega
    have hg : rango (advance x t) < rango x+2 := Nat.log_lt_of_lt_pow (by omega) he'
    omega
  have hh : 9*radio h (rango (advance x t)) ≤ limite h (rango x) := by
    have hv : radio h (rango (advance x t)) ≤ 2*radio h (rango x) := by
      apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (radio_pos _ _))
      rw [mul_pow,radio,radio,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      have hw : (rango (advance x t):ℝ) ≤ 2*rango x := by exact_mod_cast hu
      linarith only [mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ)≤(h:ℝ)+1),
        show (0:ℝ) ≤ ((h:ℝ)+1)*rango x by positivity]
    unfold limite
    linarith only [hv,radio_pos h (rango x),Nat.cast_nonneg (α:=ℝ) h]
  have h1 := (hl t le_rfl).concat (bloque (by omega) hn hy (by omega : i-t ≤ _))
  rw [Nat.add_sub_of_le he.le] at h1
  exact h1.loosen (by linarith)

theorem llega (hf : Limpio h x) (hg : Despejado m x) (hm : 14 ≤ m) (hx : 0<x) :
    Passage (2^m) x (2*limite h (rango x)) := by
  by_cases hp : x<2^m
  · refine ⟨0,hp,fun i hi => (short_accuracy hx i).loosen ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,Nat.cast_zero,mul_zero]
    have := radio_pos h (rango x)
    unfold limite
    positivity
  have hb : 15000 ≤ 2^m := le_trans (by decide : 15000 ≤ 2^14)
    (Nat.pow_le_pow_right (by decide) hm)
  let A := (range (14900*(rango x+1)+1)).filter (fun t => Recordar x t ∧ 2^m ≤ advance x t)
  have ne : A.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),low_zero _ _ _,le_of_not_gt hp⟩⟩
  let t := A.max' ne
  obtain ⟨_,ht,hz⟩ := mem_filter.mp (max'_mem A ne)
  obtain ⟨d,hd,hu,he⟩ := rebasa (hg _ ht hz)
  refine ⟨t+d,?_,tramo_final hf ht (hb.trans hz) hu⟩
  by_contra! hh
  have hl : Recordar x (t+d) := Record.extend ht he
  have hr := hasta (Nat.lt_pow_succ_log_self (by decide : 1<2) x) (by omega) hl
  have hy : t+d ∈ A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),hl,hh⟩
  have hs : t+d ≤ t := le_max' _ _ hy
  omega

#print axioms Limpio.sigue
#print axioms resta
#print axioms perfil
#print axioms tramo_final
#print axioms llega
end Ritmo
