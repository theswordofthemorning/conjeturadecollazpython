import PasoClasico

/-!
  Si el camino a una cita permanece alto, se acota el efecto relativo de
  todos los redondeos, sin exigir récord ni imponer la fecha de la cita.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}

def Preciso (M z P : ℝ) := P ≤ z ∧ 2*M*(z-P)<z

theorem remate (i : ℕ) (ha : ∀ t ≤ i, M ≤ advance x t) (hj : j ≤ i) :
    M * gain (advance x (i-j)) j ≤ advance x i := by
  refine (mul_le_mul_of_nonneg_right (ha _ (Nat.sub_le i j)) (gain_pos _ _).le).trans ?_
  rw [mul_comm]
  have hd : gain (advance x (i-j)) j * (advance x (i-j):ℝ) ≤
      advance (advance x (i-j)) j := gain_le _ _
  rwa [←Slide.add,Nat.sub_add_cancel hj] at hd

theorem redondeo (hm : 0≤M) (ha : ∀ t ≤ i, M ≤ advance x t) :
    M*((advance x i:ℝ) - gain x i*x) ≤ ((i:ℝ)+1)*advance x i := by
  have hi : M * (∑ j ∈ range i, gain (advance x (i-j)) j) ≤ (i:ℝ)*advance x i := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun j hj => remate _ ha (mem_range.mp hj).le)) ?_
    simp
  have hh : M * gain x i ≤ advance x i := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (ha 0 (Nat.zero_le _)) (gain_pos _ _).le).trans
      (gain_le x i)
  have hc := congrArg (fun v : ℝ => M*v) (centred x i)
  linarith only [hi,hh,hc,hm, Nat.cast_nonneg (α:=ℝ) (advance x i),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (advance x i))]

theorem preciso (hx : x = a*u+b) (hp : 0 < x) (hm : 1 ≤ M) (he : (advance x i:ℝ)=z)
    (ha : ∀ t ≤ i, 2*M*((i:ℝ)+1+b)+1 ≤ advance x t) :
    Preciso M z (gain x i * ((a:ℝ)*u)) := by
  let R := 2*M*((i:ℝ)+1+b)+1
  have hm0 : 0<M := by linarith
  have hr : 0<R := by unfold R; positivity
  have hx' : (x:ℝ)=(a:ℝ)*u+b := by exact_mod_cast hx
  have hg := gain_pos x i
  have hz : 0<z := by rw [←he]; exact_mod_cast positive hp i
  have hu : gain x i*x ≤ z := (gain_le x i).trans_eq he
  have hv := redondeo hr.le ha
  rw [he] at hv
  have hl : R*gain x i ≤ z := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (ha 0 (Nat.zero_le _)) hg.le).trans hu
  have hb : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have h1 : gain x i*((a:ℝ)*u) ≤ z :=
    (mul_le_mul_of_nonneg_left (by linarith only [hx',hb]) hg.le).trans hu
  refine ⟨h1,?_⟩
  by_cases e : gain x i*((a:ℝ)*u) = z
  · rw [e,sub_self,mul_zero]; exact hz
  have h2 : 0 < z-gain x i*((a:ℝ)*u) := sub_pos.mpr (lt_of_le_of_ne h1 e)
  have h3 : R * (z-gain x i*((a:ℝ)*u)) ≤ ((i:ℝ)+1+b)*z := by
    rw [hx'] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hl hb]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (i:ℝ)+1+b by positivity)
  unfold R at h3
  linarith only [h2,h3]

theorem una_fraccion (hp : Preciso M z P) (hq : Preciso M z Q)
    (hm : 1≤M) (hm' : (a:ℝ)≤M) (h : (a:ℝ)*P = (b:ℝ)*Q) :
    a=b := by
  have h1 := sub_nonneg.mpr hp.1
  have h2 := sub_nonneg.mpr hq.1
  rcases lt_trichotomy a b with h'|h'|h'
  · have hab : (a:ℝ)+1≤b := by exact_mod_cast h'
    have hq' : 0 < Q := by
      linarith only [hq.2,mul_le_mul_of_nonneg_right hm h2,h2]
    have hu := (mul_le_mul_of_nonneg_right hab hq'.le).trans h.ge
    have hv : (a:ℝ)+1 ≤ 2*M := by linarith
    linarith only [hq.2,hu,mul_le_mul_of_nonneg_right hv h2,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) h1]
  · exact h'
  · have hab : (b:ℝ)+1≤a := by exact_mod_cast h'
    have hz := mul_le_mul_of_nonneg_right (show (a:ℝ)≤2*M by linarith) h1
    have hq' : 0 < Q := by
      linarith only [hq.2,mul_le_mul_of_nonneg_right hm h2,h2]
    linarith only [hp.2,hz,h,mul_le_mul_of_nonneg_right hab hq'.le,
      mul_nonneg (show 0≤(a:ℝ)-1 by linarith [Nat.cast_nonneg (α:=ℝ) b]) h2]

#print axioms remate
#print axioms redondeo
#print axioms preciso
#print axioms una_fraccion
end RelojesLibres
