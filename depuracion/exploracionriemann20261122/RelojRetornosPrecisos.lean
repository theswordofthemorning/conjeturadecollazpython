import VicunasCorte
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace RelojRetornosPrecisos
open VicunasMenores

/-- Precisión relativa tras l pasos comunes. Se eliminan los denominadores
mediante productos enteros. El caso u=0 cubre también la igualdad. -/
theorem precision (l x u D : ℕ) (h : D*(2^l*u) ≤ x) :
    D*(I l (x+2^l*u)-I l x) ≤ I l x := by
  rw [(traslado l x u).1, Nat.add_sub_cancel_left]
  have ha := (aditivo l x).1
  have hb := Nat.mul_le_mul_left (3^(S l x)) h
  have hc : 2^l*(D*(3^(S l x)*u)) ≤ 2^l*I l x := by
    calc
      _ = 3^(S l x)*(D*(2^l*u)) := by ring
      _ ≤ _ := hb.trans ha
  exact Nat.le_of_mul_le_mul_left hc (by positivity)

/-- Cada salida contribuye a lo sumo a Q ventanas previas de largo ≤Q. -/
theorem solapamiento (M Q : ℕ) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ i ∈ Finset.range M, ∑ t ∈ Finset.range M,
      (if i≤t ∧ t<i+Q then w t else 0)) ≤
       (Q:ℝ)*(∑ t ∈ Finset.range M, w t) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw t)
  have hs : (Finset.range M).filter (fun i => i≤t ∧ t<i+Q) ⊆
      Finset.Ico (t+1-Q) (t+1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at *
    omega
  have hc := Finset.card_le_card hs
  rw [Nat.card_Ico] at hc
  exact_mod_cast (show ((Finset.range M).filter (fun i => i≤t ∧ t<i+Q)).card ≤ Q by omega)

/-- Cada espera larga entre fechas sucesivas de una misma etiqueta gasta
al menos H unidades de la duración total disponible. -/
theorem esperas (fecha : ℕ → ℕ) (hm : Monotone fecha) (H n : ℕ) :
    (∑ j ∈ Finset.range n, (if H < fecha (j+1)-fecha j then H else 0)) ≤
      fecha n - fecha 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h₁ : fecha 0 ≤ fecha n := hm (Nat.zero_le n)
    have h₂ : fecha n ≤ fecha (n+1) := hm (Nat.le_succ n)
    change _ ≤ fecha (n+1) - fecha 0
    split <;> omega

theorem ejemplo :
    (I 1 15811=23717 ∧ I 85 15811=23813) ∧
    (I 4 23717=4447 ∧ I 4 23813=4465) ∧
    (76*(23813-23717)≤23717 ∧ 23717%16=23813%16) := by decide +kernel

theorem excepcion_corta : I 15 4617=103 ∧ I 46 4617=4616 := by decide +kernel

/-- Presupuesto de una cadena una vez separados saltos largos y cortos. -/
theorem cadena (n : ℕ) (q : ℝ) (hq : 0<q) (duracion variacion coste : ℕ → ℝ)
    (hd : ∀ i, 0≤duracion i) (hv : ∀ i, 0≤variacion i) (hc : ∀ i, 0≤coste i)
    (paso : ∀ i<n, q≤duracion i ∨ 1≤(2*q)*(variacion i+coste i)) :
    (n:ℝ) ≤ (∑ i ∈ Finset.range n, duracion i/q) +
             ∑ i ∈ Finset.range n, (2*q)*(variacion i+coste i) := by
  rw [← Finset.sum_add_distrib]
  calc
    (n:ℝ) = ∑ _i ∈ Finset.range n, (1:ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos := div_nonneg (hd i) hq.le
      have hvc := mul_nonneg (by linarith : 0≤2*q) (add_nonneg (hv i) (hc i))
      rcases paso i (Finset.mem_range.mp hi) with h|h
      · have h' : 1≤duracion i/q := (le_div_iff₀ hq).mpr (by simpa using h)
        linarith
      · linarith

end RelojRetornosPrecisos

#print axioms RelojRetornosPrecisos.precision
#print axioms RelojRetornosPrecisos.solapamiento
#print axioms RelojRetornosPrecisos.esperas
#print axioms RelojRetornosPrecisos.ejemplo

#print axioms RelojRetornosPrecisos.excepcion_corta

#print axioms RelojRetornosPrecisos.cadena
