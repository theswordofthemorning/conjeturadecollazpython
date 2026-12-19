import Tarifa

/-!
  Ratón y Leonas. Comprobación entera de la desigualdad estricta.
  El denominador de la pérdida es mil millones. Los inicios se cuentan
  en progresiones aritméticas fijas y el mapa de la visita es el clásico.
-/
namespace Tramos
open CollatzLocal.Descent CollatzLocal.Descent.Record

def resto (m : ℕ) := stockRead 27 43 m (2^(m+12)-1)
def denominador (m : ℕ) := 11000000 * 2^m
def numerador (n k : ℕ) :=
  Calendar.width (n+4) * 48200 * 494 *
    (11 * (2800 * pago 0 n k + 112 * pago 80 n k) + 9968 * resto (n+k))

def Test (n k d : ℕ) : Prop :=
  10^9 * (1208 * denominador (n+k) + 1000 * numerador n k) <
      4315200 * d * denominador (n+k)

instance (n k d : ℕ) : Decidable (Test n k d) := by unfold Test; infer_instance

theorem valor_coste (n k : ℕ) (h : n+k ≤ 1024) :
    coste n k = (numerador n k : ℝ) / denominador (n+k) := by
  have hh : (n+k+1)*2^(n+k) < 2^(n+k+12)-1 := by
    have hp : 0 < 2^(n+k) := by positivity
    have := Nat.mul_le_mul_right (2^(n+k)) (show n+k+1 ≤ 1025 by omega)
    rw [pow_add _ (n+k)]
    omega
  have he : stock 27 43 (n+k) = resto (n+k) := stock_eq (by decide) hh
  unfold coste tarifa parte price numerador denominador
  rw [he, show (2*27-43 : ℕ) = 11 by rfl]
  push_cast
  field_simp
  ring

theorem certificado {n k d : ℕ} (hn : 16 ≤ n+4) (hu : n+4 ≤ 640)
    (hk : n+k ≤ 1024) (h : Test n k d) :
    Fraction (n+4) ((10^9-(d : ℝ))/10^9) := by
  refine charged_fraction hu (by have := Nat.cast_nonneg (α:=ℝ) d; linarith)
    (presupuesto k hn) ?_
  rw [valor_coste _ _ hk]
  have hp : (0 : ℝ) < denominador (n+k) := by unfold denominador; positivity
  have e : (10:ℝ)^9 * (1208 * (denominador (n+k):ℝ) + 1000 * (numerador n k:ℝ)) <
      4315200 * d * (denominador (n+k):ℝ) := by
    unfold Test at h
    exact_mod_cast h
  field_simp
  linarith only [e]

#print axioms valor_coste
#print axioms certificado
end Tramos
