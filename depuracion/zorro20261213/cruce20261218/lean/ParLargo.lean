import PadresMoviles

/-!
  Con el peso inicial ya equilibrado hace falta un prefijo para
  contraer los desplazamientos. Sólo se paga la raíz de su longitud.
-/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}

def precio (t : ℕ) (P x : ℝ) (p q : Pt) : ℝ :=
  2*P*(101+0.98^t*(size x p q-100))+P^2+(gap p q:ℝ)^2+t

theorem paso (hP : 0≤P) (hp : 0≤v x p) (hq : 0≤v x q) (t : ℕ) :
    precio t P (root x 0) (adv 0 p) (adv 0 q)+precio t P (root x 1) (adv 1 p) (adv 1 q)
      ≤ 2*precio (t+1) P x p q := by
  have hs : size (root x 0) (adv 0 p) (adv 0 q) + size (root x 1) (adv 1 p) (adv 1 q) ≤
      1.96*size x p q + 4 := by
    linarith only [mean_size hp hq,size_nonneg x p q]
  have hi := mul_le_mul_of_nonneg_left hs (by positivity : 0≤P*0.98^t)
  unfold precio
  rw [Nat.cast_succ,pow_succ (0.98:ℝ) t]
  linarith only [hi,mean_gap_square p q]

theorem contrae (hP : 0≤P) (hp : 0≤v x p) (hq : 0≤v x q) (hm : 0<m) (t : ℕ) :
    2*P*m*survive (t+m^2) p q ≤ Listas.B * precio t P x p q := by
  induction t generalizing p q x with
  | zero =>
    have hu : (m:ℝ)*survive (m^2) p q ≤ Listas.B*(1+gap p q+size x p q) :=
      fair_tail hm hp hq
    rw [Nat.zero_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0≤2*P)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ Listas.Bpos.le
    unfold precio
    rw [pow_zero,Nat.cast_zero]
    linarith only [sq_nonneg (P-(gap p q:ℝ))]
  | succ t ih =>
    have h1 := ih (adv_nn hp 0) (adv_nn hq 0)
    have h2 := ih (adv_nn hp 1) (adv_nn hq 1)
    have hv := congrArg (fun z : ℝ => 2*P*m*z) (survive_step (t+m^2) p q)
    have ht := mul_le_mul_of_nonneg_left (paso hP hp hq t) Listas.Bpos.le
    rw [Nat.succ_add]
    linarith only [h1,h2,hv,ht]

theorem offset (ha : p.2 ≤ 2^(5*n)) (hb : q.2 ≤ 2^(5*n)) (hn : 1≤n) :
    0.98^(256*n)*size 0 p q ≤ 1 := by
  have uno {p : Pt} (h : p.2 ≤ 2^(5*n)) : Real.sqrt (v 0 p) ≤ (2:ℝ)^(5*n) := by
    apply Real.sqrt_le_iff.mpr
    simp only [v,mul_zero,sub_zero]
    exact ⟨by positivity,le_trans (by exact_mod_cast h : (p.2:ℝ) ≤ 2^(5*n))
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩
  have hs : size 0 p q ≤ 64^n := by
    refine (add_le_add (uno ha) (uno hb)).trans ?_
    rw [←two_mul,←pow_succ',show (64:ℝ) = 2^6 by norm_num,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0≤(0.98:ℝ)^(256*n))).trans ?_
  rw [pow_mul,←mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

end
#print axioms paso
#print axioms contrae
#print axioms offset
end Longitud
