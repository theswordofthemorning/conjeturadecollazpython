import Capas

/-!
  Intervalo de orígenes a fecha y número de impares fijos.
  Se adapta pin_affine de Banthia 13d5a773 al recargo de tres capas.
  Una misma cota sirve para todos los orígenes de la fibra.
-/
namespace Capas
open Finset CollatzLocal.Descent CollatzLocal.Descent.Record
open CollatzLocal.Rival CollatzLocal.Slide

noncomputable def precio (z : ℕ) : ℝ := 1.462 / z + 0.1251 * recargo z

theorem no_neg (z : ℕ) : 0 ≤ recargo z := by
  unfold recargo
  have h := harm_nonneg (previos 102 z)
  have g := harm_nonneg (previos 59 z)
  have f := harm_nonneg (previos 16 z)
  positivity

theorem positivo (z : ℕ) : 0 ≤ precio z := by
  unfold precio
  have := no_neg z
  positivity

private theorem margen {z : ℕ} (hz : 2^16 ≤ z) :
    2.921 + 1/4 * z * recargo z ≤ 2 * ((z : ℝ)-47) * precio z := by
  have hl : (65536 : ℝ) ≤ z := by exact_mod_cast hz
  have hp : (0 : ℝ) < z := by linarith
  rw [precio, mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith
  · rw [← mul_assoc (2 * ((z : ℝ)-47))]
    exact mul_le_mul_of_nonneg_right (by linarith) (no_neg z)

theorem local_fijo : Calendar.Tariff precio := by
  intro z t k S hz zu hs h
  rcases S.eq_empty_or_nonempty with h0|ne
  · rw [h0,harm,sum_empty]
    exact positivo z
  let a := S.min' ne
  let b := S.max' ne
  have ha : a ∈ S := min'_mem S ne
  have hb : b ∈ S := max'_mem S ne
  obtain ⟨pa,ka,la,ea⟩ := h a ha
  obtain ⟨pb,kb,_,_⟩ := h b hb
  have zb := pb.2.2.2.2.1
  rw [show gain b t = gain a t by rw [gain,gain,ka,kb]] at zb
  have apos : 0 < (a : ℝ) := Nat.cast_pos.mpr pa.1.pos
  have gpos := gain_pos a t
  have hl : (65536 : ℝ) ≤ z := by exact_mod_cast hz
  have small : gain a t ≤ 0.0001 := by
    have hh : 10000 * z ≤ a := by
      apply le_trans _ pa.2.1
      apply (Nat.mul_le_mul_left 10000 zu.le).trans
      decide +kernel
    have he : (10000 : ℝ) * z ≤ a := by exact_mod_cast hh
    apply le_of_mul_le_mul_right _ apos
    linarith only [he,pa.2.2.2.2.1]
  have width : 2 * (S.card : ℝ) + a ≤ b + 2 := by
    exact_mod_cast parity_size (S := S) (a := a) (b := b)
      (fun x hx => ⟨(h _ hx).1.1, min'_le _ _ hx, le_max' _ _ hx⟩)
      (min'_le _ _ hb) pa.1 pb.1
  have aff := centrada hz hs pa la ea
  have mul : 2 * (S.card : ℝ) * ((z : ℝ)-47) ≤
      (2.921 + 1/4 * z * recargo z) * a := by
    calc
      _ ≤ 2 * (S.card : ℝ) * (gain a t * a) :=
        mul_le_mul_of_nonneg_left (by linarith only [pa.2.2.2.2.2]) (by positivity)
      _ = ((2 * (S.card : ℝ) + a) * gain a t - a * gain a t) * a := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ apos.le
        linarith only [mul_le_mul_of_nonneg_right width gpos.le,aff,zb,small]
  calc
    harm S ≤ ∑ _x ∈ S, 1 / (a : ℝ) := by
      refine sum_le_sum fun x hx => one_div_le_one_div_of_le apos ?_
      exact Nat.cast_le.mpr (min'_le _ _ hx)
    _ = (S.card : ℝ) / a := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      rw [div_le_iff₀ apos]
      apply le_of_mul_le_mul_left _ (show 0 < 2 * ((z : ℝ) - 47) by linarith)
      linarith only [mul,mul_le_mul_of_nonneg_right (margen hz) apos.le]

#print axioms positivo
#print axioms local_fijo
end Capas
