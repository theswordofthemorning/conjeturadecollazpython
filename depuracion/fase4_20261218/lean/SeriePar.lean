import ImparesPar

/- Cota por telescopado para las sumas a cualquier profundidad finita.
   En el texto se pasa al límite y se interpreta la masa ternaria. -/
namespace RelojPar
variable {a R L B : ℕ} {s : ℚ}

def cola (a R B L : ℕ) (s : ℚ) :=
  ancho a R (L+1) s / escala L B + 4/(3*(escala L B)^2)

def masa (P : ℕ → Finset ℕ) (B : ℕ) : ℕ → ℕ → ℚ
  | _,0 => 0
  | L,n+1 => ((P L).card:ℚ)/(escala L B)^2+masa P B (L+1) n

theorem algebra (b c d e : ℚ) (h : 0 < e) (g : b+d=2*c) :
    c/e+4/(3*e^2) = (e*b/2+1)/e^2 + (d/(2*e)+4/(3*(2*e)^2)) := by
  rw [show d=2*c-b by linarith]
  field_simp
  ring

theorem telescopio (a R B L : ℕ) (s : ℚ) :
    cola a R B L s =
      (escala L B*ancho a R L s/2+1)/(escala L B)^2 + cola a R B (L+1) s := by
  rw [cola,cola,show escala (L+1) B = 2*escala L B by
    rw [escala,escala,pow_succ']
    ring]
  apply algebra
  · unfold escala
    positivity
  · unfold ancho
    push_cast
    ring

theorem suma (P : ℕ → Finset ℕ) (hs : 0 ≤ s)
    (p : ∀ i ≥ L, ∀ z ∈ P i, abre R a B i s z) (n : ℕ) :
    masa P B L n ≤ cola a R B L s := by
  induction n generalizing L with
  | zero =>
    have w := no_neg_ancho a R (L+1) s hs
    rw [masa,cola]
    unfold escala
    positivity
  | succ n ih =>
    rw [masa,telescopio a R B L s]
    apply add_le_add
    · exact div_le_div_of_nonneg_right (cuenta hs (p L le_rfl)) (sq_nonneg _)
    · exact ih (fun i l => p i (by omega))

#print axioms telescopio
#print axioms suma
end RelojPar
