import RelojInverso

/-! Las dos filas se obtienen del mismo módulo y la misma revisión
que el resultado de ciclos. Aquí se aplican a un recorrido abierto. -/
namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

open private Collatz.first_rows Collatz.last_rows from CycleResult

abbrev Datos := Data Eval.head.get Slope.local12 2200000005500016

theorem datos (hs : SmallDescent 64) (ha : Collatz.ReturnChecks) : Datos :=
  Winding.Slope.Bounded.certified (of_descent hs).1
    ((mixed_iff _ _ _).mp (mixed_by (weaken ha.A (by decide : 2048 ≤ 100000))))
    (Collatz.first_rows ha)

theorem ocho (h : Datos) (ha : Collatz.ReturnChecks)
    (hu : x%3 ≠ 0) (hf : High x) (ht : Tall x) :
    ∃ c < 431166034846567, ∀ m : ℕ,
      Ready x (D x 0 - ↑(m*8)) (c + m*4300088629776831) :=
  successive_from h (by decide : 2200000005500000 + 16 ≤ 2200000005500016)
    (by decide) (Collatz.last_rows ha) hu hf ht

theorem intermedia (h : Datos) (hu : x%3 ≠ 0) (hf : High x)
    (hr : Ready x K c) (hs : s ≤ 4) :
    ∃ i, oddCount x i ≤ c + (550000000000000*s + 5500136) ∧ D x i ≤ K-s := by
  obtain ⟨i,hi,hal,hb⟩ := rebase h hu hf hr
  have u : DoubleRate.need s ≤ 2200000005500016 := by unfold DoubleRate.need; omega
  obtain ⟨j,hj,hd⟩ := DoubleRate.drop h u (unit_forward hu i) (high_forward hf i) hal hb
  refine ⟨i+j,?_,?_⟩
  · rw [oddCount_add,hi]
    unfold DoubleRate.need at hj
    omega
  · rw [D_add]
    omega

/-- El testigo de D puede estar antes o después de la fecha consultada. -/
theorem propaga (h : Datos) (hu : x%3 ≠ 0) (hf : High x)
    (hd : ∃ i, oddCount x i ≤ n ∧ D x i ≤ K) (hw : oddCount x j ≤ n) :
    b x j < (K:ℝ) + beta + eps * ((n:ℝ)-oddCount x j) := by
  obtain ⟨i,hi,hk⟩ := hd
  have hk' : (D x i:ℝ) ≤ K := by exact_mod_cast hk
  have hε : 0 ≤ eps := by unfold eps; positivity
  rcases le_total i j with hij|hji
  · have hn : (oddCount x j:ℝ) ≤ n := by exact_mod_cast hw
    have hp := mul_nonneg hε (sub_nonneg.mpr hn)
    linarith only [hk',hp,upper h hu hf hij]
  · have hn : (oddCount x i:ℝ) ≤ n := by exact_mod_cast hi
    have hp := mul_le_mul_of_nonneg_left hn hε
    linarith only [hk',hp,loss hf hji,upper h hu hf (le_refl i)]

end
end CotaAbierta

#print axioms CotaAbierta.datos
#print axioms CotaAbierta.ocho
#print axioms CotaAbierta.intermedia
#print axioms CotaAbierta.propaga
