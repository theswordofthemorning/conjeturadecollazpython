import Tramos
import Level.Descent.Thresholds.Bounds

/-!
  Ratón y Leonas. Dos sumas separadas, una para los sitios del último mínimo
  y otra para los estados anteriores cercanos. En la segunda suma la altura
  se mide en el propio estado anterior, incluso si el mínimo cae en otra octava.
  Se conserva el calendario y la tarifa por receptor de Rahil Banthia.
-/
namespace Tramos
open Finset CollatzLocal.Descent CollatzLocal.Descent.Record
open CollatzLocal.Rival CollatzLocal.Slide

variable {S : Finset ℕ} {n : ℕ}

noncomputable def parte (b n k : ℕ) : ℝ := (pago b n k : ℝ) / 2^(n+k)

theorem centros (k : ℕ) (h : ∀ z ∈ S, 2^(n+4) ≤ z ∧ z % 3 ≠ 0 ∧ Steep 27 43 z) :
    harm S ≤ 0.494 * parte 0 n k + 0.494 * price 27 43 (n+k) := by
  rw [harm_parts S (fun z => z < 2^(n+k+4))]
  refine add_le_add (intervalo (b:=0) ?_) (receiver_price (by decide) ?_)
  · intro z hz
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    obtain ⟨he,hu,hs⟩ := h _ hm
    exact ⟨he,hl,hu, fun m => by simpa [Affine.Clear,Above] using hs m⟩
  · intro z hz
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    exact ⟨le_of_not_gt hl,(h z hm).2⟩

theorem anterior {z y : ℕ} (hy : y ∈ Affine.near z) (hs : Steep 27 43 z)
    (m : ℕ) : Affine.Clear 80 m y := by
  obtain ⟨_,_,j,hj,ej,hc⟩ := Affine.past hy
  unfold Affine.Close at hc
  intro i hi _
  rcases le_or_gt i j with h|h
  · have := hj i h
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h.le
  have := hs u u (by omega) le_rfl
  rw [hu, joint, ej]
  omega

theorem sin_solape {z w y : ℕ} (hz : y ∈ Affine.near z) (hs : Steep 27 43 z)
    (hw : y ∈ Affine.near w) (ht : Steep 27 43 w) : z = w := by
  obtain ⟨_,_,i,hi,ei,_⟩ := Affine.past hz
  obtain ⟨_,_,j,hj,ej,_⟩ := Affine.past hw
  rw [← ei] at hs
  rw [← ej] at ht
  rw [Nat.le_antisymm (order hi ht) (order hj hs)] at ei
  exact ei.symm.trans ej

theorem cercanos (k : ℕ) (h : ∀ z ∈ S, 2^(n+4) ≤ z ∧ z % 3 ≠ 0 ∧ Steep 27 43 z) :
    ∑ z ∈ S, harm (Affine.near z) ≤ 0.494 * parte 80 n k +
      19.5 * (0.494 * price 27 43 (n+k)) := by
  classical
  have hd : Set.PairwiseDisjoint (S : Set ℕ) Affine.near := by
    intro z hz w hw hn
    exact disjoint_left.mpr fun _ hy hy' =>
      hn (sin_solape hy (h _ hz).2.2 hy' (h _ hw).2.2)
  have he : harm (S.biUnion Affine.near) = ∑ z ∈ S, harm (Affine.near z) := sum_biUnion hd
  have aux (y : ℕ) (hy : y ∈ S.biUnion Affine.near) :
      2^(n+4) ≤ y ∧ y%3 ≠ 0 ∧ ∀ m, Affine.Clear 80 m y := by
    obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
    exact ⟨(h _ hz).1.trans (Affine.past hy).1,(Affine.past hy).2.1,anterior hy (h _ hz).2.2⟩
  rw [← he, harm_parts _ (fun y => y < 2^(n+k+4))]
  refine add_le_add (intervalo (b:=80) ?_) (Affine.price_all ?_)
  · intro y hy
    obtain ⟨hm,hl⟩ := mem_filter.mp hy
    exact ⟨(aux y hm).1,hl,(aux y hm).2⟩
  · intro y hy
    obtain ⟨hm,hl⟩ := mem_filter.mp hy
    exact ⟨le_of_not_gt hl,(aux y hm).2⟩

noncomputable def tarifa (n k : ℕ) :=
  0.494 * (2.8 * parte 0 n k + 0.112 * parte 80 n k + 4.984 * price 27 43 (n+k))

theorem agregar (n k : ℕ) : Calendar.Aggregate affinePrice n (tarifa n k) := by
  intro S h
  have he : ∑ z ∈ S, affinePrice z =
      2.8 * harm S + 0.112 * ∑ z ∈ S, harm (Affine.near z) := by
    rw [harm, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by rw [affinePrice, mul_one_div]
  rw [he, tarifa]
  linarith only [centros k h, cercanos k h]

noncomputable def coste (n k : ℕ) :=
  (Calendar.width (n+4) : ℝ) * 48200 * tarifa n k

theorem presupuesto (k : ℕ) (hn : 16 ≤ n+4) :
    BandCost (fun x => ¬Enters (n+4) x) (0.011 + coste n k) := by
  intro S h
  refine Calendar.above_only hn affine_nonneg (@pin_affine) (agregar n k) ?_
  intro x hx
  obtain ⟨ho,hl,hu,hf⟩ := h x hx
  have ht (i) : 2^(n+4) ≤ advance x i := by
    by_contra! hm
    exact hf (visit_from (G := fun y => 0 < y ∧ y < 2^(n+4)) i
      ⟨0,stays_positive hl _,hm⟩)
  exact ⟨⟨ho,hl,hu,fun i => (show 128 ≤ 2^(n+4) from
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 7 ≤ n+4 by omega)).trans (ht i)⟩,ht⟩

#print axioms centros
#print axioms sin_solape
#print axioms cercanos
#print axioms agregar
#print axioms presupuesto
end Tramos
