import Ancho
import Bordes
import Visitas

/-! Suma en cada octava y control del término de Banthia en el último mínimo. -/
namespace Capas
open Finset CollatzLocal.Descent CollatzLocal.Descent.Record Tramos
open CollatzLocal.Rival CollatzLocal.Slide

noncomputable def tarifa (n k : ℕ) : ℝ :=
  0.494 / 30000 * (43860 * parte 0 n (3+k) +
    2502 * tramo 102 n k + 834 * tramo 59 n k + 278 * tramo 16 n k +
    325752 * price 27 43 (n+3+k))

theorem agregar (n k : ℕ) (hn : 16 ≤ n+4) : Calendar.Aggregate precio n (tarifa n k) := by
  intro S h
  have hv : ∑ z ∈ S, precio z = 1/30000 * (43860 * harm S +
      2502 * ∑ z ∈ S, harm (previos 102 z) +
      834 * ∑ z ∈ S, harm (previos 59 z) +
      278 * ∑ z ∈ S, harm (previos 16 z)) := by
    rw [show harm S = ∑ z ∈ S, 1 / (z : ℝ) from rfl,
      mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro z _
    unfold precio recargo
    ring
  rw [hv,tarifa]
  have hh := centros (3+k) h
  rw [← Nat.add_assoc] at hh
  linarith only [hh, suma (b:=102) k (by decide) hn h, suma (b:=59) k (by decide) hn h,
    suma (b:=16) k (by decide) hn h]

noncomputable def coste (n k : ℕ) := (Calendar.width (n+4) : ℝ) * 48200 * tarifa n k

theorem presupuesto {n : ℕ} (k : ℕ) (hn : 16 ≤ n+4) :
    BandCost (fun x => ¬Enters (n+4) x) (0.011 + coste n k) := by
  intro S h
  refine Calendar.above_only hn positivo local_fijo (agregar n k hn) ?_
  intro x hx
  obtain ⟨ho,hl,hu,hf⟩ := h x hx
  have ht (i) : 2^(n+4) ≤ advance x i := by
    by_contra! hm
    exact hf (visit_from (G:=fun y => 0 < y ∧ y < 2^(n+4)) i
      ⟨0,stays_positive hl _,hm⟩)
  exact ⟨⟨ho,hl,hu,fun i => (show 128 ≤ 2^(n+4) from
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 7 ≤ n+4 by omega)).trans (ht i)⟩,ht⟩

def piezas (b n k : ℕ) :=
  pago (min b 25) n 1 * 2^(k+2) + pago (min b 52) (n+1) 1 * 2^(k+1) +
    pago (min b 79) (n+2) 1 * 2^k + pago b (n+3) k

theorem valor_piezas (b n k : ℕ) : tramo b n k = (piezas b n k : ℝ) / 2^(n+3+k) := by
  unfold tramo parte piezas
  push_cast
  simp only [pow_add]
  field_simp

def base (m : ℕ) := 330000000 * 2^m

def entero (n k : ℕ) :=
  Calendar.width (n+4) * 48200 * 494 *
    (11 * (43860 * pago 0 n (3+k) + 2502 * piezas 102 n k +
       834 * piezas 59 n k + 278 * piezas 16 n k) + 651504 * resto (n+3+k))

theorem valor (n k : ℕ) (hu : n+3+k ≤ 1024) :
    coste n k = (entero n k : ℝ) / base (n+3+k) := by
  have hh : (n+3+k+1)*2^(n+3+k) < 2^(n+3+k+12)-1 := by
    have hp : 0 < 2^(n+3+k) := by positivity
    have := Nat.mul_le_mul_right (2^(n+3+k)) (show n+3+k+1 ≤ 1025 by omega)
    rw [pow_add _ (n+3+k)]
    omega
  have he : stock 27 43 (n+3+k) = resto (n+3+k) := stock_eq (by decide) hh
  unfold coste tarifa parte price entero base
  rw [he, show (2*27-43 : ℕ) = 11 by rfl, ← Nat.add_assoc, valor_piezas, valor_piezas, valor_piezas]
  push_cast
  field_simp
  ring

def Test (n k d : ℕ) : Prop :=
  10^9 * (1208 * base (n+3+k) + 1000 * entero n k) <
      4315200 * d * base (n+3+k)

instance (n k d : ℕ) : Decidable (Test n k d) := by unfold Test; infer_instance

theorem certificado {n k d : ℕ} (hn : 16 ≤ n+4) (hu : n+4 ≤ 640)
    (hk : n+3+k ≤ 1024) (h : Test n k d) :
    Fraction (n+4) ((10^9-(d : ℝ))/10^9) := by
  refine charged_fraction hu (by have := Nat.cast_nonneg (α:=ℝ) d; linarith)
    (presupuesto k hn) ?_
  rw [valor _ _ hk]
  have hp : (0 : ℝ) < base (n+3+k) := by unfold base; positivity
  have e : (10:ℝ)^9 * (1208 * (base (n+3+k):ℝ) + 1000 * (entero n k:ℝ)) <
      4315200 * d * (base (n+3+k):ℝ) := by
    unfold Test at h
    exact_mod_cast h
  field_simp
  linarith only [e]

#print axioms agregar
#print axioms presupuesto
#print axioms valor_piezas
#print axioms valor
#print axioms certificado
end Capas
