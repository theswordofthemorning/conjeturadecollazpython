import PuentesReloj
import ReservaInversa

/-!
  θ activa la protección del umbral en todos los pasos acelerados
  anteriores. Las dos cotas temporales se conservan con o sin ella.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}

def Pronto (θ : Prop) (B b n : ℕ) :=
  (∃ i : ℕ, collatzAccel^[i] n = b ∧ (θ → ∀ j < i, B<collatzAccel^[j] n) ∧
    (i:ℝ) ≤ 3.47606 * Real.log ((n:ℝ)/B)) ∧
  ReachWithin collatz b n ⌊(10.42818:ℝ) * Real.log ((n:ℝ)/b)⌋₊

def Meta (θ : Prop) (B b N n : ℕ) :=
  N<3*n ∧ n<N ∧ Odd n ∧ Pronto θ B b n

structure Dispuesto (θ : Prop) (B b r e t : ℕ) : Prop where
  camino : Trace b t r e
  simple : ¬TPeriodic t
  altura : 2^400000 * B ≤ t
  pasos : r ≤ 430000
  previos : θ → ∀ i<r, B < collatzAccel^[i] (oddPart t)

theorem rapidez (hb : 0<b) (h : Trace b t r e) :
    ((r+e:ℕ):ℝ) ≤ Real.logb 2 ((t:ℝ)/b) + 3*(r:ℝ) := by
  have ht := h.pos
  have hp : (2:ℝ)^e ≤ 2^(2*r)*((t:ℝ)/b) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact_mod_cast h.bounds.1
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hp
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hl
  push_cast at hl ⊢
  linarith only [hl]

theorem Dispuesto.minimo (ht : Dispuesto θ B b r e t) (hB : 0<B) :
    1024 ≤ t ∧ 4*B ≤ t := by
  have hm : 2^10*B ≤ t := (Nat.mul_le_mul_right B
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 10≤400000))).trans ht.altura
  exact ⟨(Nat.le_mul_of_pos_right _ hB).trans hm,
    (Nat.mul_le_mul_right _ (by decide : 4≤2^10)).trans hm⟩

theorem Dispuesto.largo (ht : Dispuesto θ B b r e t) (ha : 0<a) (haB : a≤B) :
    400000 ≤ Real.logb 2 ((t:ℝ)/a) := by
  have h : (2:ℝ)^400000 ≤ (t:ℝ)/a := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left _ haB).trans ht.altura
  have hr := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_ofNat] at hr
  exact hr

theorem Dispuesto.duracion (ht : Dispuesto θ B b r e t) (ha : 0<a) (haB : a≤B)
    (hn : t≤n) (hlen : (l.length:ℝ) ≤ Real.logb 2 ((n:ℝ)/t) + L3*ones l + 1)
    (hex : 2*(ones l:ℝ)-l.length ≤ 70499) :
    ((ones l+r:ℕ):ℝ) ≤ 3.47606 * Real.log ((n:ℝ)/a) ∧
    ((l.length+ones l:ℕ):ℝ) + (Real.logb 2 ((t:ℝ)/a)+3*(r:ℝ)) ≤
      10.42818 * Real.log ((n:ℝ)/a) := by
  have hτ := ht.largo ha haB
  have ht' := ht.camino.pos
  have hn' := ht'.trans_le hn
  have hp : 0 ≤ Real.logb 2 ((n:ℝ)/t) := Real.logb_nonneg (by norm_num)
    ((one_le_div (by positivity)).mpr (by exact_mod_cast hn))
  have he : Real.logb 2 ((n:ℝ)/t)+Real.logb 2 ((t:ℝ)/a) = Real.logb 2 ((n:ℝ)/a) := by
    rw [Real.logb_div (by positivity) (by positivity),Real.logb_div (by positivity) (by positivity),
      Real.logb_div (by positivity) (by positivity)]
    ring
  have hτ0 : 0 ≤ Real.logb 2 ((t:ℝ)/a) := le_trans (by norm_num) hτ
  have hr : (r:ℝ)≤430000 := by exact_mod_cast ht.pasos
  exact precio_doble hp hτ0 he hlen (timed_budget hp hτ0 (by linarith only [hτ,hr]) hex)

#print axioms rapidez
#print axioms Dispuesto.minimo
#print axioms Dispuesto.duracion
end
end Ratón.Tronco
