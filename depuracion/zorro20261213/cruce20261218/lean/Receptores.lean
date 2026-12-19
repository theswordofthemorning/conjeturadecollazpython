import Hojas
import Level.Count.Tree.Sprout
import BandaReloj

/-!
  Ratón y Leonas. Adaptado de Rahil Banthia, Level/Count/Tree/Range.lean
  y Level/Count/Main/FinishGain.lean, Apache-2.0.
  Se cambian las alturas, la longitud del tramo inverso y las constantes.
  El recuento se expresa sin suelo para N ≥ 512.
-/
namespace Ratón.Flexible
open CollatzLocal CollatzLocal.Narrow CollatzLocal.Five FourRoute
open Finset Filter CollatzPosDens.Level.FixedTime
open scoped Classical

variable {N t x C L P : ℕ} {F A : Finset ℕ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

private theorem four_times (j : ℕ) : 4 * 2 ^ j = 2 ^ (2 + j) := by
  rw [pow_add]
  rfl

private theorem factor_times (j k : ℕ) : 4 ^ j * 2 ^ k = 2 ^ (2 * j + k) := by
  rw [pow_add, pow_mul]
  rfl

theorem inferior (hc : 410000 ≤ C) (hx : 3 ^ 10834 ≤ 4 * x)
    (p : Trace x t 8434 C) : 2 ^ 410064 ≤ t := by
  have hx0 : 2 ^ 17000 ≤ x := by
    have h : (2 : ℕ) ^ 17002 ≤ 3 ^ 10834 := by decide +kernel
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ = 2 ^ (2 + 17000) := four_times 17000
      _ ≤ _ := h.trans hx
  have h : 2 ^ (2 * 8434 + 410064) ≤ 2 ^ (C + 17000) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 ^ 8434)
  calc
    _ = 2 ^ (2 * 8434 + 410064) := factor_times 8434 410064
    _ ≤ 2 ^ (C + 17000) := h
    _ = 2 ^ C * 2 ^ 17000 := pow_add _ _ _
    _ ≤ 2 ^ C * x := Nat.mul_le_mul_left _ hx0
    _ ≤ _ := p.bounds.1

theorem superior (hx : x < 3 ^ 10834)
    (h : 3 ^ 8434 * t ≤ 2 ^ C * x) : t ≤ 2 ^ (C + 3804) := by
  have h3 : 3 ^ 2400 ≤ 2 ^ 3804 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3 ^ 8434)
  calc
    _ ≤ 2 ^ C * x := h
    _ ≤ 2 ^ C * 3 ^ 10834 := Nat.mul_le_mul_left _ hx.le
    _ = 3 ^ 8434 * (2 ^ C * 3 ^ 2400) := by rw [mul_left_comm, ← pow_add]
    _ ≤ 3 ^ 8434 * (2 ^ C * 2 ^ 3804) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = _ := by rw [← pow_add]

theorem recibir (hc : 410000 ≤ C) (hx : Hoja x)
    (hr : Routed F 2400 8434 C x) :
    ∃ t, t % 3 ^ 2400 ∈ F ∧ tmap^[C] t = x ∧ Timed t ∧ t ≤ 2 ^ (C + 3804) := by
  obtain ⟨hxl,hxu,_,j,hj,E,p⟩ := hx
  obtain ⟨t,ht,hf,htx,tr,high⟩ := hr.receiver p.pos
  refine ⟨t,hf,htx,?_,superior hxl high⟩
  exact from_five_timed (p.trans tr) (inferior hc hxu tr) (by omega)

theorem grandes (hp : C + 3804 + 266 ≤ P + L) (hc : 410000 ≤ C)
    (ha : Separated A) (hm : 2 ^ L ≤ A.card)
    (hs : ∀ x ∈ A, Hoja x ∧ Routed F 2400 8434 C x) (hf : ∀ y ∈ F, Offers y)
    (hn : 2 ^ (399922 + (C + 3804)) ≤ N) :
    N ≤ 2 ^ P * (clockBand N).card := by
  refine union_count ha hm ?_
  intro x hx
  obtain ⟨l,r⟩ := hs x hx
  obtain ⟨t,hf',htx,ht,hu⟩ := recibir hc l r
  have hgap := scale_gap (u := 399922) hu hn rfl
  have hV := hf _ hf' N t ht.large rfl (at_level (lt_of_lt_of_le (by decide) ht.large) hgap)
  have ht' : 3 * t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2 ^ 2).trans
      (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 399922)))).trans hgap
  obtain ⟨U,hc',hsub,hits⟩ := hV.count ht ht'
  refine ⟨U,hc'.trans (Nat.mul_le_mul_right _ ?_),hsub,fun n h => ?_⟩
  · refine (scale_price hu (u := 266) rfl).trans ?_
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.add_comm 266 (C + 3804)).le.trans hp)
  · obtain ⟨j,hj⟩ := hits n h
    exact ⟨C + j, by rw [Function.iterate_add_apply, hj, htx]⟩

theorem banda (htree : NewTree.PrincipalTable) (h : Deficit F 2400 8434 417321 111279984)
    (hf : ∀ y ∈ F, Offers y) (hn : 512 ≤ N) :
    N ≤ 2 ^ 405924 * (clockBand N).card := by
  rcases le_total (2 ^ (399922 + (417321 + 3804))) N with hl | hl
  · obtain ⟨A, ha, hm, hs⟩ := hojas htree
    let U := {x ∈ A | Routed F 2400 8434 417321 x}
    have sub : U ⊆ A := filter_subset _ _
    have sep : Separated U := fun x hx y hy => hs x (sub hx) y (sub hy)
    have many : 2 ^ 15467 ≤ U.card := elegidas h ha hm
    exact grandes (L := 15467) (C := 417321) (by decide) (by decide) sep many
      (fun x hx => ⟨hm x (sub hx), (mem_filter.mp hx).2⟩) hf hl
  exact sprout_interpolate hn hl (by decide)

theorem masa (htree : NewTree.PrincipalTable) (h : Deficit F 2400 8434 417321 111279984)
    (hf : ∀ y ∈ F, Offers y) : 3 ≤ (2:ℝ)^405924 * Raices.atomo 1 := by
  exact Raices.Banda.cota ((eventually_ge_atTop (512:ℕ)).mono fun _ hn => banda htree h hf hn)

#print axioms inferior
#print axioms superior
#print axioms recibir
#print axioms grandes
#print axioms banda
#print axioms masa
end Ratón.Flexible
