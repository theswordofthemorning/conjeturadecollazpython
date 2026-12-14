/- Perdices para los prefijos finitos de cada centro de Mersenne.
   La hipótesis de inyectividad acaba exactamente al terminar el prefijo. -/
import DefectoMarca
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Extensiones
open Salidas TresUnos Finset

def Simple (x t : ℕ) := ∀ i j, i<t → j<t → iterar i x=iterar j x → i=j

theorem momento_peso (m : ℕ) :
    ∑ x ∈ range (2^m), (2:ℕ)^peso m x = 3^m := by
  induction m with
  | zero => simp [peso]
  | succ m ih =>
    rw [Nat.pow_succ 2, Nat.mul_two, sum_range_add, ←sum_add_distrib,
        Nat.pow_succ', ←ih, mul_sum]
    apply sum_congr rfl
    intro i _
    obtain ⟨ha,hb⟩ := hijos m i
    rw [ha,hb,Nat.pow_add,Nat.pow_add]
    rcases Nat.mod_two_eq_zero_or_one (iterar m i) with h|h <;> rw [h] <;> simp <;> omega

theorem imagen_marca (r : ℕ) :
    ((range (2^(100*r))).image (iterar (100*r))).card ≤ 3*2^(99*r) := by
  let A := range (2^(100*r))
  let B := A.filter fun n => 60*r≤peso (100*r) n
  have hh : B.card*2^(60*r)≤2^(99*r)*2^(60*r) := by
    calc B.card*2^(60*r) = ∑ _n ∈ B, (2:ℕ)^(60*r) := by simp
      _ ≤ ∑ n ∈ B, (2:ℕ)^peso (100*r) n := by
        exact sum_le_sum fun _ h => Nat.pow_le_pow_right (by decide) (mem_filter.mp h).2
      _ ≤ ∑ n ∈ A, (2:ℕ)^peso (100*r) n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = 3^(100*r) := momento_peso _
      _ ≤ 2^(99*r)*2^(60*r) := by
        rw [←Nat.pow_add, show 99*r+60*r=159*r by omega, Nat.pow_mul, Nat.pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
  have hs : B.card ≤ 2^(99*r) := Nat.le_of_mul_le_mul_right hh (Nat.two_pow_pos _)
  have hi : A.image (iterar (100*r)) ⊆
      range (2*2^(99*r)) ∪ B.image (iterar (100*r)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases he : 60*r≤peso (100*r) x
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩)
    apply mem_union_left
    apply mem_range.mpr
    have h1 : x<2^(100*r) := mem_range.mp hx
    have h2 := (PodaM.intervalo (100*r) x).2
    have h3 := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le (100*r) (peso (100*r) x))
    have h4 : 3^(peso (100*r) x)≤2^(99*r) := by
      apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (by omega : peso (100*r) x≤60*r))
      rw [Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have hv := Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul h4
      (show x+2^(100*r-peso (100*r) x)≤2^(100*r)*2 by omega))
    rw [show 2^(99*r)*(2^(100*r)*2)=2^(100*r)*(2*2^(99*r)) by ac_rfl] at hv
    exact Nat.lt_of_mul_lt_mul_left hv
  have hu := (card_le_card hi).trans (card_union_le _ _)
  rw [card_range] at hu
  exact hu.trans (by have := card_image_le (s:=B) (f:=iterar (100*r)); omega)

theorem visita_corta {x t : ℕ} (hi : Simple x t) (r : ℕ) :
    ((range t).filter fun j => iterar j x < 2^(100*r)).card ≤ 103*2^(99*r) := by
  let A := (range t).filter fun j => iterar j x < 2^(100*r)
  let B := A.filter fun j => j+100*r<t
  let f := fun j => iterar (j+100*r) x
  have hu : Set.InjOn f ↑B := by
    intro i h j k he
    have hh := hi _ _ (mem_filter.mp h).2 (mem_filter.mp k).2 he
    omega
  have he : B.image f ⊆ (range (2^(100*r))).image (iterar (100*r)) := by
    intro a h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨iterar j x,mem_range.mpr (mem_filter.mp (mem_filter.mp hj).1).2,
      (sumar j (100*r) x).symm⟩
  have hb := (card_le_card he).trans (imagen_marca r)
  rw [card_image_of_injOn hu] at hb
  have hc : A ⊆ B ∪ (range (100*r)).image (fun i => t-1-i) := by
    intro i h
    by_cases ht : i+100*r<t
    · exact mem_union_left _ (mem_filter.mpr ⟨h,ht⟩)
    have := mem_range.mp (mem_filter.mp h).1
    exact mem_union_right _ (mem_image.mpr ⟨t-1-i,mem_range.mpr (by omega),by omega⟩)
  have hd := (card_le_card hc).trans (card_union_le _ _)
  have hf := card_image_le (s:=range (100*r)) (f:=fun i => t-1-i)
  rw [card_range] at hf
  have hh := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=r))
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r≤99*r))
  change A.card≤_
  omega

noncomputable def topeS : ℝ := 103 * 2^99

theorem banda_suma {x t : ℕ} (hi : Simple x t) (r : ℕ) :
    (∑ j ∈ (range t).filter (fun j => 2^(100*r)≤ iterar j x ∧ iterar j x<2^(100*(r+1))),
       (1:ℝ)/iterar j x) * 2^r ≤ topeS := by
  let B := (range t).filter (fun j => 2^(100*r)≤ iterar j x ∧ iterar j x<2^(100*(r+1)))
  have hc : B.card≤103*2^(99*(r+1)) := by
    apply Nat.le_trans _ (visita_corta hi (r+1))
    apply card_le_card
    intro j h
    obtain ⟨hj,_,hu⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hj,hu⟩
  have he : (∑ j ∈ B, (1:ℝ)/iterar j x) * 2^(100*r) ≤ (B.card:ℝ) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _j ∈ B, (1:ℝ) := by
        apply sum_le_sum
        intro j h
        have ht : (2:ℝ)^(100*r)≤ iterar j x := by exact_mod_cast (mem_filter.mp h).2.1
        have hp : 0 < (iterar j x:ℝ) := lt_of_lt_of_le (by positivity) ht
        rw [one_div,mul_comm,←div_eq_mul_inv,div_le_one hp]
        exact ht
      _ = _ := by simp
  have hb : (B.card:ℝ)≤103*2^(99*(r+1)) := by exact_mod_cast hc
  have ht := he.trans hb
  rw [show 100*r=r+99*r by omega, pow_add,
      show 99*(r+1)=99+99*r by omega, pow_add,←mul_assoc,←mul_assoc] at ht
  exact (mul_le_mul_iff_left₀ (show (0:ℝ)<2^(99*r) by positivity)).mp ht

theorem suma_simple {x t m : ℕ} (hi : Simple x t)
    (hx : ∀ j, j<t → 2^(100*m)≤ iterar j x) :
    (∑ j ∈ range t, (1:ℝ)/iterar j x) * 2^m ≤ 2*topeS := by
  let S := fun k => ∑ j ∈ (range t).filter (fun j => iterar j x<2^(100*k)), (1:ℝ)/iterar j x
  have h (d : ℕ) : S (m+d) * 2^(m+d) + 2*topeS ≤ 2*topeS*2^d := by
    induction d with
    | zero =>
      have hz : ((range t).filter fun j => iterar j x<2^(100*m))=∅ := by
        ext j
        simp only [mem_filter,mem_range,notMem_empty,iff_false]
        exact fun h => Nat.not_le_of_lt h.2 (hx j h.1)
      simp [S,hz]
    | succ d ih =>
      let r := m+d
      let A := (range t).filter fun j => iterar j x<2^(100*r)
      let B := (range t).filter (fun j => 2^(100*r)≤ iterar j x ∧ iterar j x<2^(100*(r+1)))
      have he : ((range t).filter fun j => iterar j x<2^(100*(r+1)))=A ∪ B := by
        have hh : (2:ℕ)^(100*r)≤2^(100*(r+1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        ext j
        simp only [A,B,mem_filter,mem_range,mem_union]
        omega
      have hd : Disjoint A B := by
        rw [disjoint_left]
        intro j hj hk
        exact Nat.not_le_of_lt (mem_filter.mp hj).2 (mem_filter.mp hk).2.1
      have hs := banda_suma hi r
      change (∑ j ∈ B, (1:ℝ)/iterar j x) * 2^r ≤ topeS at hs
      change (∑ j ∈ A, (1:ℝ)/iterar j x) * 2^r + 2*topeS ≤ 2*topeS*2^d at ih
      change S (r+1) * 2^(r+1) + 2*topeS ≤ _
      unfold S
      rw [he,sum_union hd,pow_succ,pow_succ]
      nlinarith only [ih,hs]
  let v := (range t).sup fun j => iterar j x
  have hf : ((range t).filter fun j => iterar j x<2^(100*(m+v)))=range t := by
    apply filter_eq_self.mpr
    intro j hj
    have ht : iterar j x ≤ v := le_sup (f:=fun j => iterar j x) hj
    exact Nat.lt_of_le_of_lt ht (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hh := h v
  unfold S at hh
  rw [hf,pow_add,←mul_assoc] at hh
  have hp : 0≤topeS := by unfold topeS; positivity
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^v by positivity)).mp
  linarith only [hh,hp]

#print axioms momento_peso
#print axioms imagen_marca
#print axioms visita_corta
#print axioms banda_suma
#print axioms suma_simple
end Extensiones
