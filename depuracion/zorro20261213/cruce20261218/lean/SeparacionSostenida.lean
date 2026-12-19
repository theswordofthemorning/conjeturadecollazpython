import PatronComun

/-!
  Piso de la separación para una barrera fija. Si se empieza por
  encima de B, se puede exigir que el desnivel no vuelva a B en
  ninguno de los pasos comunes.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open Fuse.Couple
variable {p q : Pt} {M : ℝ}

def firme (p q : Pt) (B k x : ℕ) :=
  ∀ i≤k, B < gap (walk i x p) (walk i x q)

def fraccion (p q : Pt) (B k : ℕ) := mediaB k (marca (firme p q B k))

theorem firme_suc (hb : b<2) (h : B<gap p q) (k i : ℕ) :
    firme p q B (k+1) (2*i+b) ↔ firme (adv b p) (adv b q) B k i := by
  constructor
  · intro hs j hj
    have hx := hs (j+1) (by omega)
    rw [walk_low j i b hb,walk_low j i b hb] at hx
    exact hx
  rintro hs (_|j) hj
  · exact h
  rw [walk_low j i b hb,walk_low j i b hb]
  exact hs j (by omega)

theorem fraccion_paso (h : B<gap p q) (k : ℕ) :
    2 * fraccion p q B (k+1) =
      fraccion (adv 0 p) (adv 0 q) B k + fraccion (adv 1 p) (adv 1 q) B k := by
  have e (i : ℕ) : firme p q B (k+1) (2*i) ↔ firme (adv 0 p) (adv 0 q) B k i :=
    firme_suc (by decide : 0<2) h k i
  unfold fraccion mediaB
  rw [pow_succ' (2:ℕ),split_bits,pow_succ' (2:ℝ)]
  have ht (i : ℕ) : marca (firme p q B (k+1)) (2*i)=
      marca (firme (adv 0 p) (adv 0 q) B k) i := if_congr (e i) rfl rfl
  have hu (i : ℕ) : marca (firme p q B (k+1)) (2*i+1)=
      marca (firme (adv 1 p) (adv 1 q) B k) i :=
    if_congr (firme_suc (by decide : 1<2) h k i) rfl rfl
  simp only [ht,hu]
  field_simp

theorem fraccion_no_neg (p q : Pt) (B k : ℕ) : 0 ≤ fraccion p q B k := by
  rw [fraccion,proporcion]
  positivity

theorem cubica (h : B<gap p q) (M : ℝ) (k : ℕ) :
    2*Parejas.cubica M (k+1) (gap p q-B) ≤
      Parejas.cubica M k (gap (adv 0 p) (adv 0 q)-B) +
      Parejas.cubica M k (gap (adv 1 p) (adv 1 q)-B) := by
  have hz : 0 < gap p q-B := by omega
  have he : gap p q-1-B=gap p q-B-1 := by omega
  have hf : gap p q+1-B=gap p q-B+1 := by omega
  rcases dos_hijos (show 0<gap p q by omega) with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;>
    rw [e,f] <;> simp only [he,hf,Parejas.cubica]
  · push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (gap p q-B)]
  all_goals
    rw [Nat.cast_sub hz]
    push_cast
    exact le_of_eq (by ring)

theorem proceso (hm : 0≤M) (B k : ℕ) (p q : Pt) :
    Parejas.cubica M k (gap p q-B) ≤ 2*M^3*fraccion p q B k := by
  induction k generalizing p q with
  | zero =>
    rcases le_or_gt (gap p q) B with h|h
    · rw [Nat.sub_eq_zero_of_le h,show Parejas.cubica M 0 0=0 by simp [Parejas.cubica]]
      exact mul_nonneg (by positivity) (fraccion_no_neg ..)
    have he : fraccion p q B 0=1 := by simp [fraccion,mediaB,marca,firme,walk,h]
    rw [he,mul_one]
    exact Parejas.tope hm _
  | succ k ih =>
    rcases le_or_gt (gap p q) B with h|h
    · rw [Nat.sub_eq_zero_of_le h,show Parejas.cubica M (k+1) 0=0 by simp [Parejas.cubica]]
      exact mul_nonneg (by positivity) (fraccion_no_neg ..)
    have ht := (cubica h M k).trans (add_le_add (ih (adv 0 p) (adv 0 q))
      (ih (adv 1 p) (adv 1 q)))
    rw [←mul_add,←fraccion_paso h] at ht
    linarith only [ht]

theorem firme_raiz (h : B < gap p q) (k : ℕ) :
    1 ≤ Real.sqrt (1+3*(k:ℝ)) * fraccion p q B k := by
  let g : ℝ := ↑(gap p q-B)
  let M := Real.sqrt (g^2+3*k)
  have hg : 1≤g := by
    change 1≤(↑(gap p q-B):ℝ)
    exact_mod_cast (show 1≤gap p q-B by omega)
  have hp : 0<M := by unfold M; positivity
  have he : M^2 = g^2+3*k := Real.sq_sqrt (by positivity)
  have hi := proceso hp.le B k p q
  have hu : g≤M*fraccion p q B k := by
    apply le_of_mul_le_mul_left _ (show 0<2*M^2 by positivity)
    change 3*(M^2-↑k)*g-g^3 ≤ 2*M^3*fraccion p q B k at hi
    linarith only [hi,congrArg (fun t : ℝ => t*g) he]
  have hv : M≤g*Real.sqrt (1+3*(k:ℝ)) := by
    conv_rhs => lhs; rw [←Real.sqrt_sq (by linarith : 0≤g)]
    rw [←Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hg (n:=2)) (Nat.cast_nonneg (α:=ℝ) k)]
  apply le_of_mul_le_mul_left _ (show 0<g by linarith)
  rw [mul_one,←mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_right hv (fraccion_no_neg ..))

#print axioms firme_suc
#print axioms fraccion_paso
#print axioms fraccion_no_neg
#print axioms cubica
#print axioms proceso
#print axioms firme_raiz
end
end Baile
