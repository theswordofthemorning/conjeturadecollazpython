import EntreFechas
import EntradaAlta

namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

theorem unidad (h : Datos) (ha : Collatz.ReturnChecks) (hu : x%3 ≠ 0)
    (hf : High x) (ht : Tall x) (j : ℕ) :
    4300088629776831 * C x j + 8 * ell * oddCount x j < 8334000000000000 * ell := by
  have a := b_diff hf 0 j
  rw [zero_add,Function.iterate_zero_apply] at a
  have g := mul_lt_mul_of_pos_left (entero h ha hu hf ht j) ell_pos
  rw [← a]
  linarith only [g]

theorem minimo (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (j : ℕ) :
    4300088629776831 * C x j + 8 * ell * oddCount x j < 8334100000000000 * ell := by
  obtain ⟨ho,hf⟩ := PrecioVisitante.piso (of_descent hs).1 hm
  obtain ⟨hx,ht⟩ := altura hs hm
  cases j with
  | zero =>
    simp only [C,range_zero,sum_empty,oddCount_zero,Nat.cast_zero,mul_zero,sub_zero,add_zero]
    linarith only [ell_pos]
  | succ i =>
    have hu : shortcut x % 3 ≠ 0 := by unfold shortcut; split <;> omega
    have ht' : Tall (shortcut x) := ht.forward 1
    have e := unidad (datos hs ha) ha hu (high_forward hf 1) ht' i
    have eq : oddCount x 1 = 1 := by rw [oddCount_succ,oddCount_zero]; simpa using ho
    have c : C x 1 = g x - eta := by simp [C,eq]
    rw [Nat.add_comm i 1,cost_add,c,oddCount_add,eq,Function.iterate_one,
      Nat.cast_add,Nat.cast_one]
    linarith only [e,extra hx,margen.1]

end
end CotaAbierta

#print axioms CotaAbierta.unidad
#print axioms CotaAbierta.minimo
