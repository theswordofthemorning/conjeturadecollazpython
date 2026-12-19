import AlturasAfines

/-!
  Orden óptimo de la cola de una pareja. Las esperas no estropean la cota
  inferior. Se usa una función cúbica del desnivel. La comparación es
  uniforme incluso cuando las partículas distintas empiezan al mismo nivel.
-/
namespace Parejas
open Fuse Fuse.Linear Fuse.Couple TresPistas
noncomputable section

def cubica (M : ℝ) (n g : ℕ) := 3*(M^2-n)*g - (g:ℝ)^3

theorem tope {M : ℝ} (hm : 0≤M) (g : ℕ) : cubica M 0 g ≤ 2*M^3 := by
  unfold cubica
  push_cast
  linarith only [mul_nonneg (sq_nonneg ((g:ℝ)-M))
    (show 0 ≤ (g:ℝ)+2*M by positivity)]

theorem inferior (M : ℝ) (n : ℕ) {p q : Pt} (h : 0 < gap p q) :
    2*cubica M (n+1) (gap p q) ≤
      cubica M n (gap (adv 0 p) (adv 0 q)) + cubica M n (gap (adv 1 p) (adv 1 q)) := by
  rcases dos_hijos h with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> unfold cubica
  · push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (gap p q)]
  all_goals
    rw [Nat.cast_sub h]
    push_cast
    exact le_of_eq (by ring)

theorem martingala {M : ℝ} (hm : 0≤M) (n : ℕ) (p q : Pt) :
    cubica M n (gap p q) ≤ 2*M^3*survive n p q := by
  induction n generalizing p q with
  | zero =>
    by_cases hd : p=q
    · simp [cubica,hd,gap,survive_same]
    rw [survive_zero hd,mul_one]
    exact tope hm _
  | succ n ih =>
    rcases Nat.eq_zero_or_pos (gap p q) with hz|hz
    · rw [hz,cubica,Nat.cast_zero,mul_zero,zero_pow (by decide : 3≠0),sub_zero]
      exact mul_nonneg (by positivity) (survive_nonneg _ _ _)
    have h := (inferior M n hz).trans (add_le_add (ih (adv 0 p) (adv 0 q))
      (ih (adv 1 p) (adv 1 q)))
    rw [←mul_add,←survive_step] at h
    linarith only [h]

theorem piso (n : ℕ) (p q : Pt) :
    (gap p q:ℝ) ≤ Real.sqrt ((gap p q:ℝ)^2+3*n) * survive n p q := by
  rcases Nat.eq_zero_or_pos (gap p q) with hz|hz
  · rw [hz,Nat.cast_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (survive_nonneg _ _ _)
  let M := Real.sqrt ((gap p q:ℝ)^2+3*n)
  have hp : 0 < M := by unfold M; positivity
  have e : M^2 = (gap p q:ℝ)^2+3*n := Real.sq_sqrt (by positivity)
  have h := martingala hp.le n p q
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*M^2 by positivity)
  change 2*M^2*↑(gap p q) ≤ 2*M^2*(M*survive n p q)
  unfold cubica at h
  linarith only [h,congrArg (fun z : ℝ => z*(gap p q:ℝ)) e]

theorem empate_persiste {p q : Pt} (hd : p≠q) (hz : gap p q=0) (b : ℕ) :
    adv b p ≠ adv b q := by
  intro he
  have eh : p.1=q.1 := by unfold gap Nat.dist at hz; omega
  have es := congrArg Prod.fst he
  rw [adv_level,adv_level,eh] at es
  have el := Nat.add_left_cancel es
  have h := adv_state p b
  rw [he,adv_state,el] at h
  have e := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel h)
  rw [lift,lift,eh] at e
  exact hd (Prod.ext eh (Nat.add_right_cancel e).symm)

theorem raiz (n : ℕ) {p q : Pt} (hd : p≠q) :
    1 ≤ Real.sqrt (1+3*(n:ℝ)) * survive n p q := by
  induction n generalizing p q with
  | zero => simp [survive_zero hd]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos (gap p q) with hz|hz
    · have h := add_le_add (ih (empate_persiste hd hz 0)) (ih (empate_persiste hd hz 1))
      rw [← mul_add,←survive_step] at h
      have e : Real.sqrt (1+3*(n:ℝ)) ≤ Real.sqrt (1+3*↑(n+1:ℕ)) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      linarith only [h,mul_le_mul_of_nonneg_right e (survive_nonneg (n+1) p q)]
    have hg : (1:ℝ) ≤ gap p q := by exact_mod_cast hz
    have h : Real.sqrt ((gap p q:ℝ)^2+3*↑(n+1:ℕ)) ≤
        (gap p q:ℝ) * Real.sqrt (1+3*↑(n+1:ℕ)) := by
      conv_rhs => lhs; rw [←Real.sqrt_sq (Nat.cast_nonneg (gap p q))]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hl : 1 ≤ (gap p q:ℝ)^2 := one_le_pow₀ hg
      linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (n+1))]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<gap p q by positivity)
    rw [mul_one,←mul_assoc]
    exact (piso (n+1) p q).trans (mul_le_mul_of_nonneg_right h (survive_nonneg _ _ _))

end
#print axioms tope
#print axioms inferior
#print axioms martingala
#print axioms piso
#print axioms empate_persiste
#print axioms raiz
end Parejas
