import EnsayoVentanas

/- Una propiedad local de d entradas observada por bloques disjuntos. -/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

variable {f : ℕ → ℝ}

theorem lotes_cota (hf : Centrada d f) (k x : ℕ) :
    lotes d f k x ≤ k := by
  induction k generalizing x with
  | zero => simp [lotes]
  | succ k ih =>
    rw [lotes,Nat.cast_succ]
    linarith only [(abs_le.mp (hf.2.2 x)).2,ih (iterar d x)]

theorem lotes_lado (hf : Centrada d f) (hk : k/d≤n) (h : ℕ) :
    mediaB k (marca (fun x => 8*radio h n < lotes d f (k/d) x)) ≤ 1/2^(16*h) := by
  let l := k/d
  let t := 8*radio h n
  by_cases ht : (l:ℝ)≤t
  · have he (x : ℕ) : ¬(8*radio h n < lotes d f (k/d) x) :=
      not_lt_of_ge ((lotes_cota hf _ _).trans ht)
    simp only [marca,he,ite_false,mediaB,sum_const_zero,zero_div]
    positivity
  have hl : 0<(l:ℝ) := (mul_nonneg (by norm_num : (0:ℝ)≤8) (radio_pos h n)).trans_lt
    (lt_of_not_ge ht)
  have hn : 0<n := (show 0<l by exact_mod_cast hl).trans_le hk
  have h0 : 0<t := by unfold t radio;positivity
  let e := t/l
  have he : 0<e := div_pos h0 hl
  have hu : e≤2 := (div_le_iff₀ hl).mpr (by linarith)
  have hg : (l:ℝ)*e=t := mul_div_cancel₀ _ hl.ne'
  have hr := hf.pagar he hu k
  have hs : mediaB k (marca (fun x => 8*radio h n < lotes d f (k/d) x)) ≤
      mediaB k (marca (Baile.cola d f e k)) := by
    apply cobrar
    · intro x;unfold marca;split <;> norm_num
    intro x hx
    have hx' : Baile.cola d f e k x := hg.le.trans hx.le
    simp [marca,hx']
  apply hs.trans (hr.trans ?_)
  rw [← Real.exp_nat_mul]
  apply cobro_exp
  change (l:ℝ)*(-(e^2)/4) ≤ _
  have hv : (l:ℝ)^2*e^2 = 64*((h:ℝ)+1)*n := by
    rw [←mul_pow,hg]
    unfold t radio
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hw : (l:ℝ)≤n := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ hl
  linarith only [hv,mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ)≤(h:ℝ)+1)]

def salta (f : ℕ → ℝ) (d h n k x : ℕ) := 8*radio h n < |lotes d f (k/d) x|

theorem lotes_dos (hf : Centrada d f) (hk : k/d≤n) (h : ℕ) :
    Ley k (salta f d h n k) (2/2^(16*h)) := by
  constructor
  · intro a x
    unfold salta
    rw [(hf.1.lotes (k/d)).alarga (Nat.mul_div_le k d)]
  let G := fun f x => marca (fun z => 8*radio h n < lotes d f (k/d) z) x
  have hp (f : ℕ → ℝ) (x : ℕ) : 0≤G f x := by unfold G marca;split <;> norm_num
  apply le_trans (cobrar (f:=fun x => G f x+G (fun y => -f y) x)
    (fun x => add_nonneg (hp ..) (hp ..)) ?_ k)
  · have hh := add_le_add (lotes_lado hf hk h) (lotes_lado hf.neg hk h)
    rw [←add_div,one_add_one_eq_two] at hh
    simpa only [G,mediaB,sum_add_distrib,add_div] using hh
  intro x hx
  unfold salta at hx
  rcases lt_abs.mp hx with hx|hx
  · apply le_trans _ (le_add_of_nonneg_right (hp ..))
    simp [G,marca,hx]
  apply le_trans _ (le_add_of_nonneg_left (hp ..))
  simp [G,marca,negativos,show 8*radio h n < -lotes d f (k/d) x by linarith only [hx]]

#print axioms lotes_cota
#print axioms lotes_lado
#print axioms lotes_dos
end
end Baile.Ruta
