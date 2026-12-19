import Tarifa

/-!
  Ratón y Leonas. Adaptación de AffineNear y AffineRoof de R. Banthia,
  13d5a773. Se separan tres franjas de déficit y se hace depender el
  recargo del estado anterior. El mismo estado puede contribuir a varias
  franjas anidadas con coeficientes diferentes, una vez en cada una.
-/
namespace Capas
open Finset CollatzLocal.Descent CollatzLocal.Descent.Record
open CollatzLocal.Rival CollatzLocal.Slide
open scoped Classical

def Cerca (b y j : ℕ) : Prop := 27*j < 43*oddCount y j + b

def Rastro (b z y : ℕ) : Prop :=
  z ≤ y ∧ y % 3 ≠ 0 ∧ ∃ j, Low 27 43 y j ∧ advance y j = z ∧ Cerca b y j

noncomputable def previos (b z : ℕ) := Affine.pool.filter (Rastro b z)

variable {b x z y w j t : ℕ}

theorem testigo (hy : y ∈ previos b z) : Rastro b z y := (mem_filter.mp hy).2

theorem unico {c : ℕ} (hy : y ∈ previos b z) (hs : Steep 27 43 z)
    (hy' : y ∈ previos c w) (hs' : Steep 27 43 w) : z = w := by
  obtain ⟨_,_,i,hi,ei,_⟩ := testigo hy
  obtain ⟨_,_,j,hj,ej,_⟩ := testigo hy'
  rw [← ei] at hs
  rw [← ej] at hs'
  rw [Nat.le_antisymm (order hi hs') (order hj hs)] at ei
  exact ei.symm.trans ej

theorem futuro (hj : Low 27 43 y j) (ej : advance y j = z) (hc : Cerca b y j)
    (hs : Steep 27 43 z) (n : ℕ) : Affine.Clear b n y := by
  unfold Cerca at hc
  intro i hi _
  rcases le_or_gt i j with h|h
  · have := hj i h
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h.le
  have := hs u u (by omega) le_rfl
  rw [hu, joint, ej]
  omega

theorem anterior (hz : 2^16 ≤ z) (hp : Pinned z t x) (h : Low 27 43 x t)
    (he : advance x t = z) (hj : j < t) (hc : Cerca b (Affine.back x t j) j) :
    Affine.back x t j ∈ previos b z := by
  have hb : 2^0 + 47 ≤ advance x t := by rw [he]; omega
  have ht := h.elapsed (by decide) (by decide) (Nat.zero_le _)
    (H:=238000) hp.2.2.1 hb
  obtain ⟨hl,hr⟩ := Affine.finish h he hj.le
  have hm : Affine.back x t j ∈ Affine.pool :=
    (Affine.finite_pool (2^238000) 50000001).choose_spec x hp.2.2.1 _ (by omega : t-j < 50000001)
  exact mem_filter.mpr ⟨hm,Affine.higher hz hl hr,unit_cut hp.1 (by omega : 0 < t - j),j,hl,hr,hc⟩

noncomputable def cargo (b y j : ℕ) : ℝ := if Cerca b y j then gain y j else 0

theorem cargos (b : ℕ) (hz : 2^16 ≤ z) (hs : Steep 27 43 z) (hp : Pinned z t x)
    (h : Low 27 43 x t) (he : advance x t = z) :
    (∑ j ∈ range t, cargo b (Affine.back x t j) j) ≤ (z : ℝ) * harm (previos b z) := by
  let J := (range t).filter fun j => Cerca b (Affine.back x t j) j
  have sub : J.image (Affine.back x t) ⊆ previos b z := by
    rw [image_subset_iff]
    intro j hj
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    exact anterior hz hp h he (mem_range.mp hj) hc
  have inj : Set.InjOn (Affine.back x t) J := fun _ hi _ hj =>
    Affine.injective hs h he (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  simp only [cargo]
  rw [← sum_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harm_sub sub) (Nat.cast_nonneg _))
  rw [harm, sum_image inj, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp (mem_filter.mp hj).1
  obtain ⟨hl,hr⟩ := Affine.finish h he hj'.le
  have hh : 0 < Affine.back x t j := lt_of_lt_of_le (by omega : 0 < z) (Affine.higher hz hl hr)
  have hc : gain (Affine.back x t j) j * (Affine.back x t j : ℝ) ≤ z := hr ▸ gain_le _ _
  rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hh)]
  exact hc

noncomputable def techo (j : ℕ) : ℝ := 2/27 * roof (j+1)

theorem serie (n : ℕ) : ∑ j ∈ range n, roof j ≤ 185.683 := by
  have uno : ∑ j ∈ range 43, roof j + (3 : ℝ)^27 / 2^43 * 185.683 ≤ 185.683 := by
    have hs : 1000 * (roofNum 43 : ℝ) + 3^27 * 185683 ≤ 185683 * 2^43 := by
      exact_mod_cast (show 1000 * roofNum 43 + 3^27 * 185683 ≤ 185683 * 2^43 by decide +kernel)
    rw [← roof_sum 43] at hs
    field_simp
    linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 43 with hn|hn
    · apply le_trans _ (le_trans (le_add_of_nonneg_right (by positivity)) uno)
      exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (by
        intro j _ _; unfold roof; positivity)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn.le
      rw [sum_range_add]
      simp only [roof_period, ← mul_sum]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (ih k (by omega))
        (by positivity)) _).trans uno

theorem techo_suma (t : ℕ) : ∑ j ∈ range t, techo j ≤ 13.681 := by
  have h := serie (t+1)
  rw [sum_range_succ'] at h
  have hi : roof 0 = 1 := by norm_num [roof]
  simp only [techo, ← mul_sum]
  linarith only [h,hi]

private theorem escala {m : ℕ} (h : 43 * (oddCount y j + m) ≤ 27 * (j+1)) :
    (3 : ℝ)^m * gain y j ≤ 27 * techo j := by
  have hh : oddCount y j + m ≤ 27 * (j+1) / 43 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  rw [gain, ← mul_div_assoc, ← pow_add, add_comm m]
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hh) (by positivity : (0 : ℝ) ≤ 2^j)).trans_eq ?_
  rw [techo, roof, pow_succ]
  ring

theorem tres (h : Low 27 43 y j) :
    gain y j ≤ techo j + 2/3 * cargo 102 y j +
      2/9 * cargo 59 y j + 2/27 * cargo 16 y j := by
  have hm : 43 * oddCount y j ≤ 27 * j := by simpa [advance] using h.left (Nat.zero_le _)
  unfold cargo Cerca
  by_cases h1 : 27*j < 43 * oddCount y j + 16
  · rw [ite_eq_left h1, ite_eq_left (by omega : 27*j < 43 * oddCount y j + 59),
      ite_eq_left (by omega : 27*j < 43 * oddCount y j + 102)]
    linarith only [escala (y:=y) (j:=j) (m:=0) (by omega)]
  rw [ite_eq_right h1]
  by_cases h2 : 27*j < 43 * oddCount y j + 59
  · rw [ite_eq_left h2, ite_eq_left (by omega : 27*j < 43 * oddCount y j + 102)]
    linarith only [escala (y:=y) (j:=j) (m:=1) (by omega)]
  rw [ite_eq_right h2]
  split
  · linarith only [escala (y:=y) (j:=j) (m:=2) (by omega)]
  · linarith only [escala (y:=y) (j:=j) (m:=3) (by omega)]

noncomputable def recargo (z : ℕ) : ℝ :=
  2/3 * harm (previos 102 z) + 2/9 * harm (previos 59 z) + 2/27 * harm (previos 16 z)

theorem centrada (hz : 2^16 ≤ z) (hs : Steep 27 43 z) (hp : Pinned z t x)
    (h : Low 27 43 x t) (he : advance x t = z) :
    4 * (z : ℝ) + 2 ≤ gain x t * (4 * x + 2) + (13.681 + z * recargo z) := by
  have hu := sum_le_sum (s:=range t) fun j hj =>
    tres (Affine.finish h he (mem_range.mp hj).le).1
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hu
  have hc := centred x t
  rw [he] at hc
  rw [hc]
  refine add_le_add le_rfl (hu.trans ?_)
  unfold recargo
  linarith only [techo_suma t, cargos 102 hz hs hp h he, cargos 59 hz hs hp h he,
    cargos 16 hz hs hp h he]

#print axioms unico
#print axioms futuro
#print axioms cargos
#print axioms serie
#print axioms tres
#print axioms centrada
end Capas
