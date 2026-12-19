import RepiteBloques

/-!
  Se permite pedir el mismo test tras un prefijo fijo de i pasos, a
  partir de una progresión impar de orígenes. El reloj es el del índice
  de la progresión y permanece común a todas las ramas.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

variable {P : ℕ → Prop} {H : ℕ → ℕ → Prop}

def marca (P : ℕ → Prop) (x : ℕ) : ℝ := if P x then 1 else 0

def rara (H : ℕ → ℕ → Prop) :=
  (∀ k, Local k (marca (H k))) ∧ Summable (fun k => mediaB k (marca (H k)))

theorem proporcion (P : ℕ → Prop) (k : ℕ) :
    mediaB k (marca P) = (#{x ∈ range (2^k) | P x}:ℝ)/2^k := by
  simp [mediaB,marca,sum_boole]

theorem cobrar (he : ∀ x, 0≤f x) (h : ∀ x, P x → 1≤f x) (k : ℕ) :
    mediaB k (marca P) ≤ mediaB k f := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  unfold marca
  split
  · exact h x ‹_›
  · exact he x

theorem divide_serie {a : ℕ → ℝ} (ha : ∀ n, 0≤a n) (hs : Summable a)
    (hd : 0<d) (i : ℕ) : Summable (fun k => a ((k-i)/d)) := by
  rw [←summable_nat_add_iff i]
  simp only [Nat.add_sub_cancel]
  apply summable_of_sum_range_le (c:=(d:ℝ)*∑' k, a k) (fun _ => ha _)
  intro n
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_mul_of_pos_left n hd))
    (fun _ _ _ => ha _)).trans
  rw [total_plazos a hd]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => ha _)) (by positivity)

theorem rara.corre (h : rara H) (i : ℕ) :
    rara (fun k x => H (k-i) (iterar (min k i) x)) := by
  have ht (k : ℕ) : min k i+(k-i)=k := by omega
  constructor
  · intro k
    have hp := (h.1 (k-i)).lee (min k i)
    rw [ht] at hp
    exact hp
  rw [←summable_nat_add_iff i]
  have e (k : ℕ) : mediaB (k+i) (marca (fun x =>
      H (k+i-i) (iterar (min (k+i) i) x))) = mediaB k (marca (H k)) := by
    rw [Nat.add_sub_cancel,min_eq_right (by omega),add_comm k]
    exact desplaza (h.1 k) i
  simp_rw [e]
  exact h.2

theorem rara.serie (h : rara H) (hw : Odd w) (c : ℕ) (hm : 0<m) :
    Summable (costeQ (fun x => H (plazo m x) (c+w*x))) := by
  let G := fun k x => marca (H k) (c+w*x)
  have hp : ∀ k n x, G k (2^k*n+x)=G k x := by
    intro k n x
    unfold G
    rw [show c+w*(2^k*n+x) = 2^k*(w*n)+(c+w*x) by ring,h.1 k]
  have hs : media G = fun k => mediaB k (marca (H k)) := by
    funext k
    exact (h.1 k).gira hw c
  have ht : Summable (media G) := by rw [hs]; exact h.2
  refine transferencia (B:=fun k x => H k (c+w*x)) (g:=G) hp ?_ ?_ ht hm
  · intro k n
    unfold G marca
    split <;> norm_num
  intro k x he
  simp [G,marca,he]

theorem conserva {P Q : ℕ → Prop} (hp : ¬Summable (costeQ P))
    (hq : Summable (costeQ Q)) : ¬Summable (costeQ (fun x => P x ∧ ¬Q x)) := by
  intro hs
  apply hp
  refine suma_subconjunto ?_ (serie_union hs hq)
  intro x h
  by_cases h' : Q x
  · exact Or.inr h'
  exact Or.inl ⟨h,h'⟩

#print axioms proporcion
#print axioms cobrar
#print axioms divide_serie
#print axioms rara.corre
#print axioms rara.serie
#print axioms conserva
end
end Baile
