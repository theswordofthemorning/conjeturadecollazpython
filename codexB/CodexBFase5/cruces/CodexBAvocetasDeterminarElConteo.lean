import CodexBAvocetasSumasDeBinomiales

/- Codex B · R742 · Avocetas. Los d+1 primeros valores de una suma de binomiales de grado a lo sumo d determinan todos los demás. Se puede sumar una familia finita. -/
namespace CodexBAvocetasDeterminarElConteo
open Finset
open CodexBAvocetasSumasDeBinomiales

variable {f g : ℕ → ℕ} {d D : ℕ}

theorem sube (l : d≤D) (h : Newton d f) : Newton D f := by
  obtain ⟨a,u⟩ := h
  refine ⟨fun k=>if k≤d then a k else 0,fun t=>?_⟩
  rw [u,valor,valor]
  calc
    _ = ∑ k ∈ range (d+1),(if k≤d then a k else 0)*t.choose k := by
      refine sum_congr rfl fun k e=>?_
      rw [ite_eq_left (by have := mem_range.mp e;omega)]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) fun k _ v=>?_
      rw [mem_range] at v
      rw [ite_eq_right (by omega),zero_mul]

theorem familia {α : Type} (S : Finset α) (F : α → ℕ → ℕ)
    (h : ∀ a∈S, Newton d (F a)) : Newton d (fun t=>∑ a ∈ S,F a t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using constante d 0
  | @insert a S v ih =>
    simp only [sum_insert v]
    exact suma (h a (mem_insert_self ..)) (ih fun b e=>h b (mem_insert_of_mem e))

theorem corta {t : ℕ} (l : t≤d) (a : ℕ → ℕ) : valor d a t=valor t a t := by
  symm
  refine sum_subset (range_mono (by omega)) fun k _ h=>?_
  rw [mem_range] at h
  rw [Nat.choose_eq_zero_of_lt (by omega),mul_zero]

theorem unica (u : Newton d f) (v : Newton d g) (h : ∀ k≤d, f k=g k) : f=g := by
  obtain ⟨a,e⟩ := u
  obtain ⟨b,z⟩ := v
  have q : ∀ k≤d, a k=b k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro l
      have y := h k l
      rw [e,z,corta l,corta l,valor,valor,sum_range_succ,sum_range_succ,
        Nat.choose_self,mul_one,mul_one] at y
      have c : ∑ i ∈ range k,a i*k.choose i=∑ i ∈ range k,b i*k.choose i := by
        refine sum_congr rfl fun i m=>?_
        rw [ih i (mem_range.mp m) (by have := mem_range.mp m;omega)]
      rw [c] at y
      omega
  funext t
  rw [e,z,valor,valor]
  refine sum_congr rfl fun k m=>?_
  rw [q k (by have := mem_range.mp m;omega)]

end CodexBAvocetasDeterminarElConteo
#print axioms CodexBAvocetasDeterminarElConteo.sube
#print axioms CodexBAvocetasDeterminarElConteo.familia
#print axioms CodexBAvocetasDeterminarElConteo.corta
#print axioms CodexBAvocetasDeterminarElConteo.unica
