import CodexBFilasEnteras

/- Codex B · Suma por restos y permutación de los tritos que quedan
   al multiplicar por una potencia de dos. -/
namespace CodexBReparte
open Finset
variable {M q u a : ℕ}

theorem columnas {A : Type*} [AddCommMonoid A] (M q : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (M*q), f i =
      ∑ j ∈ range M, ∑ i ∈ range q, f (j+M*i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun i _=>by rw [add_comm])

theorem permuta {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (h : ∀ x t, f (x+M*t)=f x) (l : 0<M) (e : M.Coprime u) (a : ℕ) :
    ∑ i ∈ range M, f (a+u*i) = ∑ i ∈ range M, f i := by
  let g := fun i=>(a+u*i)%M
  have b : Set.InjOn g (range M : Set ℕ) := by
    intro x r y s v
    have t : u*x≡u*y [MOD M] := Nat.ModEq.add_left_cancel' a v
    exact (Nat.ModEq.cancel_left_of_coprime e t).eq_of_lt_of_lt (mem_range.mp r) (mem_range.mp s)
  have d : (range M).image g=range M := by
    apply eq_of_subset_of_card_le
    · intro i z
      obtain ⟨j,_,rfl⟩ := mem_image.mp z
      exact mem_range.mpr (Nat.mod_lt _ l)
    rw [card_image_of_injOn b]
  calc
    _ = ∑ i ∈ range M, f (g i) := by
      apply sum_congr rfl
      intro i _
      have t := h ((a+u*i)%M) ((a+u*i)/M)
      rwa [Nat.mod_add_div] at t
    _ = _ := by rw [←sum_image b,d]

end CodexBReparte
#print axioms CodexBReparte.columnas
#print axioms CodexBReparte.permuta
