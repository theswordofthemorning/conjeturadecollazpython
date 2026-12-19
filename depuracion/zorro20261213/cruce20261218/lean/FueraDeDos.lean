import UniformeTres

/-!
  Probabilidad de que se conserven más de d estados entre todos los que
  parten de A. Para d=2 se cobra por terna sólo después del recorte.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}
variable {A : SetP} {N j : ℕ} {a : ℝ}
variable {d : ℕ}

def indica (d : ℕ) (A : SetP) (k u : ℕ) : ℝ :=
  if (A.image (walk k u)).card ≤ d then 0 else 1

def mu (d : ℕ) (A : SetP) (k : ℕ) := media (indica d A) k

theorem mu_pos (d : ℕ) (A : SetP) (k : ℕ) : 0 ≤ mu d A k := by
  unfold mu media indica
  exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem mu_le (d : ℕ) (A : SetP) (k : ℕ) : mu d A k ≤ 1 := by
  have hu : ∑ i ∈ range (2^k), indica d A k i ≤ ∑ _ ∈ range (2^k:ℕ), (1:ℝ) := by
    refine sum_le_sum fun i _ => ?_
    unfold indica
    split <;> norm_num
  unfold mu media
  rw [div_le_iff₀ (by positivity),one_mul]
  simpa using hu

theorem paso (d : ℕ) (A : SetP) (k : ℕ) :
    2*mu d A (k+1) = mu d (push A 0) k + mu d (push A 1) k := by
  have he (u b : ℕ) (hb : b<2) :
      indica d A (k+1) (2*u+b) = indica d (push A b) k u := by
    have h : walk (k+1) (2*u+b) = walk k u ∘ adv b := funext (walk_low _ _ _ hb)
    rw [indica,h,push,indica,image_image]
  have h (u : ℕ) : indica d A (k+1) (2*u) = indica d (push A 0) k u :=
    he u 0 (by decide)
  unfold mu media
  rw [pow_succ' (2:ℕ),split_bits,pow_succ' (2:ℝ)]
  simp only [h,he _ 1 (by decide)]
  ring

def triple (k i : ℕ) (v : Pt × Pt × Pt) : ℝ :=
  if sinPar v.1 v.2.1 v.2.2 k i then 1 else 0

theorem triple_pos (k i : ℕ) (v : Pt × Pt × Pt) : 0 ≤ triple k i v :=
  by unfold triple; split <;> norm_num

theorem muestra (A : SetP) (k i : ℕ) :
    indica 2 A k i ≤ ∑ z ∈ A ×ˢ A ×ˢ A, triple k i z := by
  unfold indica
  split
  · exact sum_nonneg (fun _ _ => triple_pos _ _ _)
  rename_i h
  obtain ⟨p,hp,q,hq,r,hr,he⟩ := tres_mem (s:=A) (k:=k) (x:=i) h
  have hz : (p,q,r) ∈ A ×ˢ A ×ˢ A := mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hr⟩⟩
  have ht : triple k i (p,q,r)=1 := by simp only [triple,he,ite_true]
  rw [←ht]
  exact single_le_sum (fun z _ => triple_pos k i z) hz

theorem familias (A : SetP) (k : ℕ) :
    mu 2 A k ≤ ∑ z ∈ A ×ˢ A ×ˢ A, costo k z.1 z.2.1 z.2.2 := by
  unfold mu media
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=range (2^k)) (fun i _ =>
    muestra A k i)) (by positivity : 0≤(2:ℝ)^k)).trans ?_
  rw [sum_comm,sum_div]
  refine sum_le_sum fun z _ => div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro i _
  by_cases h : sinPar z.1 z.2.1 z.2.2 k i
  · rw [triple,ite_eq_left h]
    exact le_of_eq (ite_eq_left (show walk k i z.1 ≠ walk k i z.2.1 ∧
      walk k i z.2.1 ≠ walk k i z.2.2 ∧ walk k i z.2.2 ≠ walk k i z.1 from h)).symm
  rw [triple,ite_eq_right h]
  split <;> norm_num

theorem tres (hn : 1 ≤ (N:ℝ)) (hl : Levels A N) (hv : Valid A x)
    (ha : 0≤a) (hj : a^1000 ≤ (1:ℝ)+j) :
    (1+(j:ℝ))*a*mu 2 A j ≤ (A.card:ℝ)^3*(C*N^4*(1+mass A x)) := by
  refine (mul_le_mul_of_nonneg_left (familias A j) (by positivity :
    0 ≤ (1+(j:ℝ))*a)).trans ?_
  rw [mul_sum]
  have h (z : Pt × Pt × Pt) (hz : z ∈ A ×ˢ A ×ˢ A) :
      (1+(j:ℝ))*a*costo j z.1 z.2.1 z.2.2 ≤ C*N^4*(1+mass A x) := by
    obtain ⟨hp,hz⟩ := mem_product.mp hz
    obtain ⟨hq,hr⟩ := mem_product.mp hz
    exact cualquier hn hl hv hp hq hr ha hj
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_product,card_product]
  push_cast
  ring

end
#print axioms mu_pos
#print axioms mu_le
#print axioms paso
#print axioms familias
#print axioms tres
end Listas
