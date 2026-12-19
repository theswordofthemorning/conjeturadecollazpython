import VarianzaPeso

/-! Costo del acoplamiento con toda la referencia de longitud adaptada.
  La referencia incluye w copias completas de las palabras. -/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}

theorem crece (j b : ℕ) : iterar j b ≤ 2^j*b := by
  induction j generalizing b with
  | zero => simp [iterar]
  | succ j ih =>
    rw [iterar,pow_succ,Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (by unfold T; split <;> omega))

theorem baja_base (hw : w ≤ 2^n) (hp : p.1≤n) (hr : r < cantidad p w) :
    (base (largo p) r).2 ≤ 2^(5*n) := by
  refine (crece _ _).trans ?_
  refine le_trans (Nat.mul_le_mul_left _ (hr.le.trans (Nat.mul_le_mul_left _ hw))) ?_
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold largo; omega)

def letras (n m : ℕ) := 256*n+m^2

theorem una (hm : 0<m) (hn : 1≤n) (ha : p.2 ≤ 2^(5*n)) (hb : q.2 ≤ 2^(5*n)) :
    2*Real.sqrt n*m*survive (letras n m) p q ≤
      Listas.B*(461*(n:ℝ)+(gap p q:ℝ)^2) := by
  have h1 : 0≤v 0 p := by simp [v]
  have h2 : 0≤v 0 q := by simp [v]
  have h3 : Real.sqrt n ≤ (n:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by positivity,le_self_pow₀ (by exact_mod_cast hn) (by decide)⟩
  refine (contrae (Real.sqrt_nonneg n) h1 h2 hm (256*n)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ Listas.Bpos.le
  have h4 : 101+(0.98:ℝ)^(256*n)*(size 0 p q-100) ≤ 102 := by
    linarith only [offset ha hb hn,show (0:ℝ) ≤ 0.98^(256*n) by positivity]
  unfold precio
  rw [Real.sq_sqrt (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg n)]

def K := 231*Listas.B
theorem Kpos : 0<K := mul_pos (by norm_num) Listas.Bpos

theorem toda (hm : 0<m) (hn : 1≤n) (hv : w≤2^n)
    (hp : p.1≤n) (ha : p.2 ≤ 2^(5*n)) :
    m*(∑ r ∈ range (cantidad p w), survive (letras n m) p (base (largo p) r))
      ≤ K*Real.sqrt n*(cantidad p w:ℝ) := by
  have h := sum_le_sum (s:=range (cantidad p w)) (fun _ hr =>
    una hm hn ha (baja_base hv hp (mem_range.mp hr)))
  rw [←mul_sum,←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  have hu : (largo p:ℝ) ≤ 2*n := by
    unfold largo
    exact_mod_cast Nat.mul_le_mul_left 2 hp
  have he := (equilibra w p).trans_le
    (mul_le_mul_of_nonneg_left hu (by positivity : 0≤(cantidad p w:ℝ)))
  have hg := mul_le_mul_of_nonneg_left he Listas.Bpos.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.sqrt n by positivity)
  have ht := congrArg (fun z : ℝ => Listas.B*z*cantidad p w)
    (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n))
  have hh : 0 ≤ Listas.B*n*(cantidad p w:ℝ) := mul_nonneg (mul_nonneg Listas.Bpos.le (Nat.cast_nonneg _)) (by positivity)
  unfold K
  linarith only [h,hg,ht,hh]

end
#print axioms baja_base
#print axioms una
#print axioms toda
end Longitud
