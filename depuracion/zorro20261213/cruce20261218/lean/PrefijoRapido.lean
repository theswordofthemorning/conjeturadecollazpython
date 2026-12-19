import AjustePadres

/-!
  Un prefijo cuesta a lo sumo dos pasos clásicos y un paso acelerado
  por paso de T. La altura pagada se mide respecto al origen y.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime Salidas Reinicios
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {K : ℕ}
set_option exponentiation.threshold 2048
open Longitud
open Power Pace Rival Slide Descent Raices Five
local notation "clk" => CollatzLocal.Power.clock
variable {α β : ℝ}

theorem paga {n : ℕ} (hy : 0<y) (hf : 2^b*y≤x)
    (hp : (n:ℝ) ≤ α*Real.log y) (ha : 0≤α) (hd : (d:ℝ)≤α*(b*Real.log 2)) :
    n+d≤⌊α*Real.log x⌋₊ := by
  have h : (2:ℝ)^b*y ≤ x := by exact_mod_cast hf
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  apply Nat.le_floor
  rw [Nat.cast_add]
  linarith only [hp,hd,mul_le_mul_of_nonneg_left hl ha]

theorem cambia (hy : 1<y) (hx : 0<x) (he : tmap^[d] x=tmap y)
    (h : Deadline α β y) :
    ∃ t q, First collatz x t ∧ First collatzAccel (oddPart x) q ∧
      t≤⌊α*Real.log y⌋₊+2*d ∧ q≤⌊β*Real.log y⌋₊+d := by
  obtain ⟨i,hi⟩ := first_hit h.settles
  cases i with
  | zero => exact False.elim (hy.ne' hi.1)
  | succ i =>
    obtain ⟨hc,ho⟩ := clocks (by omega : 0<y) hi
    obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := h
    have hc' := le_of_not_gt fun hv => hc.2 a hv ha'
    have ho' := le_of_not_gt fun hv => ho.2 b hv hb'
    have hr : tmap^[d+i] x=1 := by
      rw [Nat.add_comm,Function.iterate_add_apply,he]
      exact (shifted hi).1
    have hm : collatz^[clk x (d+i)] x=1 := (ordinary _ _).trans hr
    obtain ⟨v,hv⟩ := first_hit (x:=x) ⟨_,hm⟩
    have hle : v≤d+i := le_of_not_gt (fun hh => hv.2 _ hh hr)
    have hv' : oddCount x v ≤ oddCount x (d+i) := by
      obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hle
      rw [hp,Slide.joint]
      exact Nat.le_add_right _ _
    have hx' := count_le x d
    have ho'' : oddCount x (d+i) ≤ oddCount y (i+1)+d := by
      have hh : advance x d=advance y 1 := he
      rw [Nat.add_comm i,Slide.joint,Slide.joint (x:=y),hh]
      omega
    obtain ⟨h1,h2⟩ := clocks hx hv
    refine ⟨_,_,h1,h2,?_,by omega⟩
    unfold CollatzLocal.Power.clock at hc' ⊢
    omega

theorem mantiene (hy : 1<y) (hf : 2^b*y≤x)
    (he : tmap^[d] x=tmap y) (hd : d≤2*b)
    (ha : 6≤α) (hb : 3≤β) (h : Deadline α β y) : Deadline α β x := by
  have hy' : 0<y := by omega
  obtain ⟨t,q,ht,hq,ht',hq'⟩ := cambia hy (lt_of_lt_of_le (by positivity) hf) he h
  have hl := Real.log_natCast_nonneg y
  have h0 : 0 ≤ (b:ℝ) * Real.log 2 :=
    mul_nonneg (by positivity) (le_of_lt (Real.log_pos (by norm_num)))
  have hd' : (d:ℝ) ≤ 2*b := by exact_mod_cast hd
  have hL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) b)
  have ha' : 0≤α := by linarith
  have hb' : 0≤β := by linarith
  refine ⟨⟨t,ht'.trans (paga hy' hf (Nat.floor_le (mul_nonneg ha' hl)) ha' ?_),ht.1⟩,
    q,hq'.trans (paga hy' hf (Nat.floor_le (mul_nonneg hb' hl)) hb' ?_),hq.1⟩
  · push_cast
    linarith only [hd',hL,mul_le_mul_of_nonneg_right ha h0,Nat.cast_nonneg (α:=ℝ) b]
  linarith only [hd',hL,mul_le_mul_of_nonneg_right hb h0,Nat.cast_nonneg (α:=ℝ) b]

#print axioms mantiene
#print axioms paga
#print axioms cambia
end
end Destino
