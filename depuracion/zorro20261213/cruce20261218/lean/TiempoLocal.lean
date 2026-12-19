import Empates

/-!
  Presupuesto finito a cualquier horizonte. Se toma el techo auxiliar M
  por encima de todos los niveles alcanzables y se cancela al final.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple Finset
noncomputable section
set_option exponentiation.threshold 10000
variable {p q : Pt} {x : ℝ} {M : ℕ} {f : ℕ → ℝ}

def tasa (i : ℕ) := if i=0 then 1 else tarifa i
def restante (i : ℕ) (p q : Pt) := if i=0 then 0 else localiza i p q

theorem cabe (i : ℕ) (p q : Pt) : restante i p q ≤ tasa i * gap p q := by
  rcases Nat.eq_zero_or_pos i with hi|hi
  · simp [restante,hi]
  simpa only [restante,tasa,ite_eq_right hi.ne'] using cota hi p q

def presupuesto (M : ℕ) (f : ℕ → ℝ) (i : ℕ) (x : ℝ) (p q : Pt) :=
  tasa i * cost M f x p q - M * (restante i p q:ℝ)

theorem no_neg (hf : Curve M f) (i : ℕ) (x : ℝ) (p q : Pt) :
    0 ≤ presupuesto M f i x p q := by
  apply sub_nonneg.mpr
  have h := mul_le_mul_of_nonneg_left (cost_ge hf x p q) (Nat.cast_nonneg (α:=ℝ) (tasa i))
  rw [mul_left_comm] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast cabe i p q

theorem avance (hM : 0 < M) (hf : Curve M f) (i : ℕ) (hp : 0 ≤ v x p) (hq : 0 ≤ v x q)
    (hd : p ≠ q) (hg : gap p q < M) :
    presupuesto M f i (root x 0) (adv 0 p) (adv 0 q) +
    presupuesto M f i (root x 1) (adv 1 p) (adv 1 q) +
    2 * M * (marca i p q:ℝ) ≤ 2 * presupuesto M f i x p q := by
  unfold presupuesto
  have base := cost_step hM hf hp hq hd hg
  rcases Nat.eq_zero_or_pos i with hi|hi
  · subst i
    simp only [restante,tasa,ite_true,Nat.cast_zero,Nat.cast_one,mul_zero,sub_zero,one_mul]
    by_cases he : gap p q = 0
    · simpa [marca,hd,he] using empate hM hf hp hq hd he
    simp only [marca,he,and_false,ite_false,Nat.cast_zero,mul_zero,add_zero]
    linarith only [base]
  have h : (2:ℝ)*(restante i p q + (marca i p q:ℝ)) ≤
      (restante i (adv 0 p) (adv 0 q):ℝ) + restante i (adv 1 p) (adv 1 q) := by
    simp only [restante,ite_eq_right hi.ne']
    exact_mod_cast paso hi p q
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) M),
    mul_le_mul_of_nonneg_left base (Nat.cast_nonneg (α:=ℝ) (tasa i)),
    Nat.cast_nonneg (α:=ℝ) (tasa i)]

def peso (i k : ℕ) (p q : Pt) :=
  (∑ r ∈ range (2^k), (marca i (walk k r p) (walk k r q):ℝ)) / (2:ℝ)^k

theorem parte (i k : ℕ) (p q : Pt) :
    2*peso i (k+1) p q =
      peso i k (adv 0 p) (adv 0 q) + peso i k (adv 1 p) (adv 1 q) := by
  unfold peso
  rw [pow_succ' (2:ℕ),split_bits,pow_succ' (2:ℝ)]
  have h (r : ℕ) (v : Pt) : walk (k+1) (2*r) v = walk k r (adv 0 v) := by
    simpa using walk_low k r 0 (by decide) v
  simp only [h,walk_low k _ 1 (by decide)]
  ring_nf

theorem doble (i n : ℕ) (p q : Pt) :
    2 * (∑ j ∈ range (n+1), peso i j p q) =
      2*(marca i p q:ℝ) + (∑ j ∈ range n, peso i j (adv 0 p) (adv 0 q)) +
        ∑ j ∈ range n, peso i j (adv 1 p) (adv 1 q) := by
  rw [sum_range_succ',mul_add,Finset.mul_sum,sum_congr rfl (fun j _ => parte i j p q),
    sum_add_distrib,show peso i 0 p q=(marca i p q:ℝ) by simp [peso,walk]]
  ring

theorem parcial (hM : 0 < M) (hf : Curve M f) (i n : ℕ)
    (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) (hg : gap p q + n ≤ M) :
    M * (∑ j ∈ range n, peso i j p q) ≤ presupuesto M f i x p q := by
  induction n generalizing x p q with
  | zero => simpa using no_neg hf i x p q
  | succ n ih =>
    by_cases he : p = q
    · subst q
      simpa [peso,marca] using no_neg hf i x p p
    have a := ih (adv_nn hp 0) (adv_nn hq 0) (by have := gap_step p q 0; omega)
    have b := ih (adv_nn hp 1) (adv_nn hq 1) (by have := gap_step p q 1; omega)
    have h := avance hM hf i hp hq he (by omega)
    linarith only [a,b,h,congrArg (fun y : ℝ => (M:ℝ)*y) (doble i n p q)]

theorem ocupacion (i n : ℕ) (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    (∑ j ∈ range n, peso i j p q) ≤ (tasa i:ℝ)*2^5200*(1+gap p q+size x p q) := by
  let M := gap p q + n + 1
  have hm : 0 < M := Nat.succ_pos _
  obtain ⟨f,hf⟩ := curve_exists M hm
  have h := parcial hm hf i n hp hq (Nat.le_succ _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by exact_mod_cast hm)
  refine h.trans ((sub_le_self _ (by positivity)).trans ?_)
  apply le_trans (mul_le_mul_of_nonneg_left (cost_up hm hf x p q) (Nat.cast_nonneg (tasa i)))
  exact le_of_eq (by ring)

end
#print axioms avance
#print axioms parte
#print axioms doble
#print axioms parcial
#print axioms ocupacion
end Parejas
