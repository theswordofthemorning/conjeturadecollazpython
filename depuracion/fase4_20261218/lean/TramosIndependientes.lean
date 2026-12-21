import BasesPorCortes

/-! Diferencias hacia adelante y niveles hacia atrás. En cada corte m los
dos espacios comparten Y m, incluso si alguna diferencia se anula. -/
namespace CortesLineales
open Finset Module Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def cambio (Y : ℕ → V) : ℕ → V
  | 0 => Y 0
  | i+1 => Y (i+1) - Y i

theorem dentro {Y : ℕ → V} {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) :
    Y i ∈ generado Y I := subset_span ⟨i,hi,rfl⟩

theorem contiene {Y : ℕ → V} {I : Finset ℕ} {U : Submodule ℚ V}
    (h : ∀ i ∈ I, Y i ∈ U) : generado Y I ≤ U := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

theorem prefijo (Y : ℕ → V) (n : ℕ) :
    generado (cambio Y) (range (n+1)) = generado Y (range (n+1)) := by
  apply le_antisymm
  · apply contiene
    intro i hi
    cases i with
    | zero => exact dentro hi
    | succ i =>
      exact sub_mem (dentro hi) (dentro (mem_range.mpr (by rw [mem_range] at hi; omega)))
  · apply contiene
    intro i hi
    induction i with
    | zero => exact dentro (Y := cambio Y) hi
    | succ i ih =>
      have h := dentro (Y := cambio Y) hi
      rw [cambio] at h
      simpa using add_mem h (ih (mem_range.mpr (by rw [mem_range] at hi; omega)))

variable [FiniteDimensional ℚ V]

theorem contacto {Y : ℕ → V} {s m : ℕ} (hm : m ≤ s) (h : Y m ≠ 0) :
    finrank ℚ (generado Y (range (s+1))) + 1 ≤
    finrank ℚ (generado (cambio Y) ((range (s+1)).filter fun i => i ≤ m)) +
    finrank ℚ (generado Y ((range (s+1)).filter fun i => m ≤ i)) := by
  have iz : ((range (s+1)).filter fun i => i ≤ m) = range (m+1) := by
    ext
    simp only [mem_range, mem_filter]
    omega
  rw [iz,prefijo]
  let L := generado Y (range (m+1))
  let R := generado Y ((range (s+1)).filter fun i => m ≤ i)
  have full : generado Y (range (s+1)) ≤ L ⊔ R := by
    apply contiene
    intro i hi
    by_cases hi' : i ≤ m
    · exact le_sup_left (a := L) (b := R) (dentro (mem_range.mpr (by omega)))
    · exact le_sup_right (a := L) (b := R) (dentro (mem_filter.mpr ⟨hi,by omega⟩))
  have comun : Y m ∈ L ⊓ R :=
    ⟨dentro (by simp),dentro (mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl⟩)⟩
  have hne : (⊥ : Submodule ℚ V) < L ⊓ R := by
    refine lt_of_le_not_ge bot_le ?_
    intro hb
    exact h (hb comun)
  have pos := Submodule.finrank_lt_finrank_of_lt hne
  have hs := Submodule.finrank_mono full
  change _ ≤ finrank ℚ L + finrank ℚ R
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  omega

end CortesLineales

#print axioms CortesLineales.prefijo
#print axioms CortesLineales.contacto
