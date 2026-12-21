import EtiquetasPar

/- Sólo se cuenta el origen impar una vez en cada longitud.
   La cota de anchura puede ser fraccionaria. -/
namespace RelojPar
open Finset
variable {P : Finset ℕ} {u b : ℚ}

theorem impares_intervalo (p : ∀ x ∈ P, x%2=1 ∧ u ≤ (x:ℚ) ∧ (x:ℚ) < b)
    (e : u≤b) : (P.card:ℚ) ≤ (b-u)/2+1 := by
  by_cases h : P.Nonempty
  · let a := P.min' h
    let c := P.max' h
    have ac : a ≤ c := le_max' _ _ (min'_mem _ h)
    have m : P.card ≤ (Icc (a/2) (c/2)).card := by
      apply card_le_card_of_injOn (fun x => x/2)
      · intro x q
        have l : a ≤ x := min'_le _ _ q
        have g : x ≤ c := le_max' _ _ q
        exact mem_Icc.mpr ⟨Nat.div_le_div_right l,Nat.div_le_div_right g⟩
      · intro x q y r d
        have hx := (p _ q).1
        have hy := (p _ r).1
        change x/2=y/2 at d
        omega
    have l := p a (min'_mem _ h)
    have g := p c (max'_mem _ h)
    rw [Nat.card_Icc] at m
    have j : 2*(P.card:ℚ)+(a:ℚ) ≤ (c:ℚ)+2 := by
      exact_mod_cast (show 2*P.card+a ≤ c+2 by omega)
    linarith only [j,l.2.1,g.2.2]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    linarith

theorem no_neg_ancho (a R L : ℕ) (s : ℚ) (p : 0 ≤ s) :
    0 ≤ ancho a R L s := by
  unfold ancho A factor
  positivity

theorem cuenta {a R B L : ℕ} {s : ℚ} (hs : 0 ≤ s)
    (p : ∀ z ∈ P, abre R a B L s z) :
    (P.card:ℚ) ≤ escala L B * ancho a R L s / 2 + 1 := by
  have w := no_neg_ancho a R L s hs
  have f := impares_intervalo p
    (mul_le_mul_of_nonneg_left (sub_le_self _ w) (by unfold escala; positivity))
  linarith only [f]

#print axioms impares_intervalo
#print axioms cuenta
end RelojPar
