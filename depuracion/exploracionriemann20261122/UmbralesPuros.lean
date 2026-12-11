import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace UmbralesPuros

/-- La diferencia de los dos mínimos no decrece al quitar una fecha si el
corrector presente está por debajo de la diferencia de los mínimos de la cola. -/
theorem quitar_fecha (p r A B : ℝ) (h : r≤A-B) :
    r ≤ min (p+r) A - min p B ∧
    min (p+r) A - min p B ≤ A-B := by
  by_cases hp : p≤B
  · have hpa : p+r≤A := by linarith
    simp [min_eq_left hp,min_eq_left hpa,h]
  · rw [min_eq_right (by linarith : B≤p)]
    constructor
    · have h₁ : B+r≤p+r := by linarith
      have h₂ : B+r≤A := by linarith
      linarith [le_min h₁ h₂]
    · linarith [min_le_right (p+r) A]

/-- A, B son los logaritmos de los pisos físico y homogéneo, p el logaritmo
del esqueleto y r el del cociente corrector con la normalización inicial.
En las fechas con B_j=B_{j+1} el salto físico cobra del exceso disponible. -/
theorem presupuesto (A B p r : ℕ → ℝ) (n : ℕ)
    (ha : ∀ j<n, A j=min (p j+r j) (A (j+1)))
    (hb : ∀ j<n, B j=min (p j) (B (j+1)))
    (hr : ∀ j<n, r j≤A (j+1)-B (j+1)) :
    (∑ j ∈ Finset.range n, if B j=B (j+1) then A (j+1)-A j else 0) ≤
         (A n-B n)-(A 0-B 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun j hj => ha j (by omega))
      (fun j hj => hb j (by omega)) (fun j hj => hr j (by omega))
    have hg := (quitar_fecha (p n) (r n) (A (n+1)) (B (n+1)) (hr n (by omega))).2
    rw [←ha n (by omega), ←hb n (by omega)] at hg
    rw [Finset.sum_range_succ]
    by_cases he : B n=B (n+1)
    · rw [if_pos he]
      linarith
    · rw [if_neg he]
      linarith

end UmbralesPuros

#print axioms UmbralesPuros.quitar_fecha
#print axioms UmbralesPuros.presupuesto
