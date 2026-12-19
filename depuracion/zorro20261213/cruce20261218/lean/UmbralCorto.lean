import EntradaUniversal

/-!
  Se aplican a la nueva entrada las composiciones de Landing y Meeting
  de Banthia. El precio ahora es válido con la reserva calculada para
  el árbol de Ratón y Leonas.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}

theorem Datos.aterriza (datos : Datos) (_hb : b ≤ B) (hB : B < 2 * b) (hu : ¬ 3 ∣ b)
    (hn : 2 ^ (841393 : ℕ) * (22 * b) ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ FastAt B b n) ∧
      N ≤ 2 ^ (424738 : ℕ) * (22 * b) * A.card := by
  obtain ⟨z,k,ho,hz,hl,hh,hk,he⟩ := last_predecessor hu
  have final : FirstAt B b z (k+1) := by
    apply FirstAt.prepend _ (hB.trans_le hl)
    rw [collatz_of_odd ho, he]
    have e : FirstAt B b b 0 := ⟨rfl, fun j h => (Nat.not_lt_zero _ h).elim⟩
    simpa only [zero_add] using e.halves hB k
  obtain ⟨A,ha,hc⟩ := datos.umbral ho le_rfl hz
    ((Nat.mul_le_mul_left (2 ^ (841393 : ℕ)) hh).trans hn)
  refine ⟨A, fun n h => ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4⟩ := ha n h
    exact ⟨h1,h2,h3, fast_join h3.pos (by clear * - hB; omega) hl
      (Nat.succ_le_succ hk) final hB
      (fast_of_entry ho h3 h4)⟩
  · have ha' : N ≤ 2 ^ (424738 : ℕ) * z * A.card := hc
    exact ha'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 ^ (424738 : ℕ)) hh))

theorem Datos.fondo (datos : Datos) (hb : Bottom b) (hn : 2 ^ (841393 : ℕ) * b ≤ N) :
    N ≤ 2 ^ (424738 : ℕ) * b * (arrivals b N).card := by
  classical
  obtain ⟨A, ha, hA⟩ := datos.umbral hb.1 le_rfl hb.2.1 hn
  have sub : A ⊆ arrivals b N := by
    intro y hy
    obtain ⟨hl, hu, ho, he⟩ := ha y hy
    have hs := stays ho (minimum_of_entry hb he) le_rfl
    obtain ⟨i, hi, _, ht⟩ := he.1
    exact mem_filter.mpr ⟨mem_range.mpr hu, hl, ho, fun j =>
      le_of_not_gt (fun h => hs ⟨j,h⟩), he.2, i, Nat.le_floor ht, hi⟩
  have hc : N ≤ 2 ^ (424738 : ℕ) * b * A.card := hA
  exact hc.trans (Nat.mul_le_mul_left _ (card_le_card sub))

theorem Datos.banda (datos : Datos) (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j) (hm : x ≤ M)
    (hn : 2 ^ (841393 : ℕ) * rim M ≤ N) :
    N ≤ 2 ^ (424738 : ℕ) * rim M * (bandHits M N).card := by
  classical
  obtain ⟨b, hl, hu, hb, _⟩ := thin_minimum hx hd hm
  have hc := datos.fondo hb ((Nat.mul_le_mul_left _ hu).trans hn)
  apply hc.trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
  apply card_le_card
  intro y hy
  obtain ⟨hy', ha, ho, hmin, ⟨i, _, hit⟩, _⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy', ha, ho, b, hl, hu, ⟨i, hit⟩, hmin⟩

theorem Datos.repite (datos : Datos)
    (ht : ∀ K, ∃ M N : ℕ, K≤M ∧ 2^841393*rim M≤N ∧
      2^424738*rim M*(bandHits M N).card<N) :
    ∀ x : ℕ, 0<x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  apply ordinary_repeat_of_accel
  intro x hx
  obtain ⟨M,N,hM,hN,hthin⟩ := ht x
  by_contra! h
  apply hthin.not_ge
  apply datos.banda hx _ hM hN
  intro i j he
  exact le_antisymm (not_lt.mp fun hji => h j i hji he.symm)
    (not_lt.mp fun hij => h i j hij he)

#print axioms Datos.aterriza
#print axioms Datos.fondo
#print axioms Datos.banda
#print axioms Datos.repite
end
end Ratón.Tronco
