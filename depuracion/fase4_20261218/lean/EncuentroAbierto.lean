import PrecioAbierto

namespace CotaAbierta
open Winding Winding.Shift Winding.History Winding.History.OpenPath
open Winding.History.OpenPath.FiniteWindow Winding.SlopeProducts.Deadline
open Winding.SlopeOrigin Winding.Slope.Bounded Winding.Slope.Bounded.Eight
open Real Finset
noncomputable section

variable {x y i j n c m s t l : ℕ} {K : ℤ}

/-- Se conserva la dependencia explícita del peso del visitante, sin
tope en ninguna de las dos fechas y con cualquier signo del desfase. -/
theorem continua (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) :
    ell * 431166034846567 * (4300088629776831 * ((j:ℝ)-l) -
        6815479227973696 * ((oddCount x j:ℝ)-oddCount y l)) <
      8334100000000000 * ell +
        (4300088629776831 * eta - 8 * ell) * oddCount y l := by
  have hx : 0 < x := by have := hm.1; omega
  have a := minimo hs ha hm j
  have d := PrecioVisitante.menos y l
  have hlog : log x ≤ log y :=
    log_le_log (by exact_mod_cast hx) (by exact_mod_cast hm.2 j l y hy he)
  rw [cost_log hx] at a
  rw [cost_log hy,he] at d
  norm_num [P,Q] at a d
  linarith only [a,d,hlog]

theorem lineal (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) :
    (1000000000000000000:ℤ) * (4300088629776831 * ((j:ℤ)-l) -
        6815479227973696 * ((oddCount x j:ℤ)-oddCount y l)) <
      19330000000000000000 + 637 * (oddCount y l:ℤ) := by
  have a := continua hs ha hm hy he
  have d := mul_le_mul_of_nonneg_right margen.2.le (Nat.cast_nonneg (α := ℝ) (oddCount y l))
  have e : (1000000000000000000:ℝ) * (4300088629776831 * ((j:ℝ)-l) -
        6815479227973696 * ((oddCount x j:ℝ)-oddCount y l)) <
      19330000000000000000 + 637 * (oddCount y l:ℝ) := by
    apply lt_of_mul_lt_mul_left _ ell_pos.le
    linarith only [a,d,ell_pos]
  exact_mod_cast e

theorem mil_billones (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (hy : 0 < y)
    (he : shortcut^[l] y = shortcut^[j] x) (hw : oddCount y l ≤ 1000000000000000) :
    (4300088629776831:ℤ) * ((j:ℤ)-l) -
        6815479227973696 * ((oddCount x j:ℤ)-oddCount y l) ≤ 19 := by
  have hw' : (oddCount y l:ℤ) ≤ 1000000000000000 := by exact_mod_cast hw
  by_contra! ht
  have hu := Int.add_one_le_of_lt ht
  linarith only [hu,hw',lineal hs ha hm hy he]

theorem cualquier_fecha (hs : SmallDescent 64) (ha : Collatz.ReturnChecks)
    (hm : PrecioVisitante.Minimo x) (j : ℕ) :
    4300088629776831*j ≤ 6815479227973696 * oddCount x j + 19 := by
  have hy : 0 < shortcut^[j] x := positive_iterates (by have := hm.1; omega) j
  have h := mil_billones hs ha hm hy (j := j) (l := 0) rfl (by rw [oddCount_zero]; decide)
  rw [oddCount_zero] at h
  omega

end
end CotaAbierta

#print axioms CotaAbierta.continua
#print axioms CotaAbierta.lineal
#print axioms CotaAbierta.mil_billones
#print axioms CotaAbierta.cualquier_fecha
