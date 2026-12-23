import CodexBSeries

/- Codex B · Si cada diferencia se copia de un índice menor, sin repetir la
   fuente y con razón acotada bajo uno, los errores de coste finito bastan. -/
namespace CodexBContraccion
open Filter Finset Auditoria
noncomputable section
variable {f g a b : ℕ → ℝ} {q : ℕ → ℕ} {P : ℕ → Prop} {K : ℕ}

def peso (f g : ℕ → ℝ) (n : ℕ) : ℝ := |f n - g n| / (n + (1:ℝ))

theorem positivo (f g : ℕ → ℝ) (n : ℕ) : 0 ≤ peso f g n := by
  unfold peso
  positivity

theorem copia (e : Casi f a) (t : Casi g b)
    (r : ∀ᶠ n in atTop, P n → (K+1)*(q n+1) ≤ K*(n+1))
    (i : Set.InjOn q {n | P n})
    (h : ∀ n, P n → a n=f (q n) ∧ b n=g (q n))
    (z : ∀ n, ¬ P n → a n=b n) : Casi f g := by
  classical
  let w := peso f g
  let E := fun n => peso f a n + peso g b n
  let D := fun n => if P n ∧ (K+1)*(q n+1) ≤ K*(n+1) then w (q n) else 0
  let R := fun n => if P n → (K+1)*(q n+1) ≤ K*(n+1) then E n else w n
  have pos : ∀ n, 0 ≤ w n := positivo f g
  have posR : ∀ n, 0 ≤ R n := by
    intro n
    dsimp [R,E]
    split
    · exact add_nonneg (positivo ..) (positivo ..)
    · exact pos n
  have sr : Summable R := by
    have s : Summable E := Summable.add e t
    apply s.congr_atTop
    filter_upwards [r] with n hn
    exact (ite_eq_left hn).symm
  have una (n : ℕ) : ((K:ℝ)+1)*w n ≤ ((K:ℝ)+1)*R n + K*D n := by
    have hd : 0 ≤ D n := by dsimp [D]; split <;> simp [pos]
    unfold R
    split
    case isFalse => exact le_add_of_nonneg_right (by positivity)
    case isTrue hr =>
      have l : w n ≤ E n + peso a b n := by
        unfold w E peso
        rw [← add_div,← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [abs_sub_le (f n) (a n) (g n),abs_sub_le (a n) (b n) (g n),
          abs_sub_comm (g n) (b n)]
      have c : ((K:ℝ)+1)*peso a b n ≤ K*D n := by
        by_cases p : P n
        · have v : ((K:ℝ)+1)*((q n:ℝ)+1) ≤ (K:ℝ)*((n:ℝ)+1) := by exact_mod_cast hr p
          obtain ⟨l₁,l₂⟩ := h n p
          simp only [D,ite_eq_left (And.intro p (hr p)), w,peso,l₁,l₂]
          rw [← mul_div_assoc,← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [mul_le_mul_of_nonneg_right v (abs_nonneg (f (q n)-g (q n)))]
        · simp [peso,z n p,D,p]
      exact (mul_le_mul_of_nonneg_left l (by positivity : 0≤(K:ℝ)+1)).trans
        (by rw [mul_add];exact add_le_add le_rfl c)
  have total (N : ℕ) : (∑ n ∈ range N, D n) ≤ ∑ n ∈ range N, w n := by
    let s := (range N).filter fun n => P n ∧ (K+1)*(q n+1) ≤ K*(n+1)
    have p : Set.InjOn q (s : Set ℕ) :=
      fun x l y j a => i (mem_filter.mp l).2.1 (mem_filter.mp j).2.1 a
    have inc : s.image q ⊆ range N := by
      intro j hj
      obtain ⟨x,t,rfl⟩ := mem_image.mp hj
      obtain ⟨m,_,b⟩ := mem_filter.mp t
      exact mem_range.mpr (lt_of_le_of_lt (by
        by_contra! l
        nlinarith only [b,Nat.mul_le_mul_left K (show x+1≤q x+1 by omega),
          Nat.zero_le (q x)]) (mem_range.mp m))
    have l := sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => pos j)
    rw [sum_image p] at l
    simpa only [s,sum_filter,D] using l
  have bound (N : ℕ) : (∑ n ∈ range N, w n) ≤ ((K:ℝ)+1)*∑' n, R n := by
    have l := sum_le_sum (s:=range N) (fun n _=>una n)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at l
    have m := sr.sum_le_tsum (range N) (fun n _=>posR n)
    nlinarith only [l,mul_le_mul_of_nonneg_left (total N) (Nat.cast_nonneg K : (0:ℝ)≤K),
      mul_le_mul_of_nonneg_left m (by positivity : 0≤(K:ℝ)+1)]
  change Summable w
  refine summable_of_sum_le (c:=((K:ℝ)+1)*∑' n,R n) pos ?_
  intro s
  apply le_trans _ (bound (s.sup id+1))
  exact sum_le_sum_of_subset_of_nonneg
    (fun n l=>mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) l))) (fun n _ _=>pos n)

end
end CodexBContraccion
#print axioms CodexBContraccion.copia
