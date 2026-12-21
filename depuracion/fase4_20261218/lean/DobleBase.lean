import TramosIndependientes

namespace CortesLineales
open Finset Module Submodule
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem reversa {J : Finset ℕ} {s m : ℕ} (hm : m ≤ s) :
    (J.filter fun i => s-i ≤ s-m) = J.filter fun i => m ≤ i := by
  ext i
  simp only [mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro he
    by_contra! hi
    exact (lt_irrefl _) (lt_of_lt_of_le (Nat.sub_lt_sub_left (lt_of_lt_of_le hi hm) hi) he)
  · exact fun hi => Nat.sub_le_sub_left hi s

theorem seleccion (Y : ℕ → V) (s : ℕ) (h : ∀ m ≤ s, Y m ≠ 0) :
    ∃ I J : Finset ℕ, I ⊆ range (s+1) ∧ J ⊆ range (s+1) ∧
      LinearIndepOn ℚ (cambio Y) I ∧ LinearIndepOn ℚ Y J ∧
      generado (cambio Y) I = generado Y (range (s+1)) ∧
      generado Y J = generado Y (range (s+1)) ∧
      ∀ m ≤ s, (I.filter fun i => m < i).card + 1 ≤
        (J.filter fun i => m ≤ i).card := by
  obtain ⟨I,hI,libI,izq,ai⟩ := base (cambio Y) id (range (s+1))
  obtain ⟨J,hJ,libJ,der,aj⟩ := base Y (fun i => s-i) (range (s+1))
  rw [prefijo] at izq
  refine ⟨I,J,hI,hJ,libI,libJ,izq,der,fun m hm => ?_⟩
  specialize ai m
  change generado (cambio Y) (I.filter fun i => i ≤ m) =
    generado (cambio Y) ((range (s+1)).filter fun i => i ≤ m) at ai
  specialize aj (s-m)
  rw [reversa hm, reversa hm] at aj
  have hi : LinearIndepOn ℚ (cambio Y) (I.filter fun i => i ≤ m) :=
    libI.mono (coe_subset.mpr (filter_subset ..))
  have hj : LinearIndepOn ℚ Y (J.filter fun i => m ≤ i) :=
    libJ.mono (coe_subset.mpr (filter_subset ..))
  have c := contacto hm (h m hm)
  rw [← ai, ← aj, cuenta hi, cuenta hj, ← izq, cuenta libI] at c
  have part := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => i ≤ m)
  simp only [not_le] at part
  omega

end CortesLineales

#print axioms CortesLineales.seleccion
