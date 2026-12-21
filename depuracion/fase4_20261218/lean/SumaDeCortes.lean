import DobleBase

namespace CortesLineales
open Finset

/-- f i cuenta las divisiones hasta terminar la i-ésima marca. -/
def fecha (D : ℕ → ℕ) (i : ℕ) : ℕ := ∑ u ∈ range i, D u

theorem capas {I : Finset ℕ} {s : ℕ} (D w : ℕ → ℕ)
    (hw : ∀ i ∈ I, w i ≤ s) :
    ∑ i ∈ I, fecha D (w i) =
      ∑ u ∈ range s, (I.filter fun i => u < w i).card * D u := by
  have aux (u : ℕ) :
      (I.filter fun i => u < w i).card * D u =
      ∑ i ∈ I, if u < w i then D u else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have eq : ((range s).filter fun u => u < w i) = range (w i) := by
    ext u
    have := hw i hi
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, eq]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- En los lugares real y 3 se usan diferencias. En 2 se usa el nivel.
Incluso con dependencias se recupera el peso de la última fecha. -/
theorem dos_bases (Y : ℕ → V) (s : ℕ) (h : ∀ m ≤ s, Y m ≠ 0) :
    ∃ I J : Finset ℕ, I ⊆ range (s+1) ∧ J ⊆ range (s+1) ∧
      LinearIndepOn ℚ (cambio Y) I ∧ LinearIndepOn ℚ Y J ∧
      generado (cambio Y) I = generado Y (range (s+1)) ∧
      generado Y J = generado Y (range (s+1)) ∧
      ∀ D, fecha D s + ∑ i ∈ I, fecha D (i-1) ≤ ∑ j ∈ J, fecha D j := by
  obtain ⟨I,J,hI,hJ,libI,libJ,izq,der,comun⟩ := seleccion Y s h
  refine ⟨I,J,hI,hJ,libI,libJ,izq,der,fun D => ?_⟩
  have hp : ∀ i ∈ I, i-1 ≤ s := by
    intro i hi
    have := mem_range.mp (hI hi)
    omega
  have hq : ∀ i ∈ J, i ≤ s := fun i hi => Nat.le_of_lt_succ (mem_range.mp (hJ hi))
  rw [capas (I := I) D (fun i => i-1) hp, capas (I := J) D (fun i => i) hq]
  unfold fecha
  rw [← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  have he : (I.filter fun i => u < i-1) = I.filter fun i => u+1 < i := by
    ext i
    simp only [mem_filter, Nat.lt_sub_iff_add_lt]
  have hf : (J.filter fun i => u < i) = J.filter fun i => u+1 ≤ i := rfl
  rw [he,hf, add_comm, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (comun (u+1) (mem_range.mp hu))

end CortesLineales

#print axioms CortesLineales.dos_bases
