import FilaLibre

/-!
  Un control superior del capital para la primera fusión de tres
  partículas. Lo importante es que el coeficiente cuadrático sea pequeño.
-/
namespace Listas
open Finset Fuse Fuse.Linear Fuse.Couple Fuse.Steering TresPistas
open scoped Classical
noncomputable section
variable {p q r : Pt} {x t : ℝ} {k n : ℕ}

def suma (f : Pt → Pt → ℝ) (p q r : Pt) := f p q+f q r+f r p
def S (p q r : Pt) := suma (fun a b => (gap a b:ℝ)^2) p q r
def F (p q r : Pt) := suma (fun a b => (gap a b:ℝ)^4) p q r

theorem Spos (p q r : Pt) : 0 ≤ S p q r := by unfold S suma; positivity
theorem Fpos (p q r : Pt) : 0 ≤ F p q r := by unfold F suma; positivity

theorem reserva_le (n : ℕ) : reserva n ≤ n*(n+1) := by
  induction n with
  | zero => simp [reserva]
  | succ n ih => exact (incremento n).trans (by linarith)

theorem campo_le (p q : Pt) :
    (campo p q:ℝ) ≤ 16*(gap p q:ℝ)^2+320*((gap p q:ℝ)+1) := by
  have h1 : 2*reserva (gap p q/2) ≤ gap p q*gap p q := by
    let j := gap p q/2
    by_cases hh : j=0
    · have he : gap p q/2=0 := hh
      simp [he,reserva]
    calc
      _ ≤ 2*(j*(j+1)) := Nat.mul_le_mul_left _ (reserva_le j)
      _ ≤ (2*j)*(2*j) := by
        have : 1 ≤ j := by omega
        nlinarith
      _ ≤ _ := Nat.mul_le_mul (by unfold j; omega) (by unfold j; omega)
  have h2 : (2:ℤ)*reserva (gap p q/2) ≤ (gap p q:ℤ)*gap p q := by exact_mod_cast h1
  have h3 : campo p q ≤ 16*(gap p q:ℤ)^2+320*((gap p q:ℤ)+1) := by
    unfold campo
    linarith only [h2,(peaje_E (gap p q) (offset (gap p q) p q)).2]
  exact_mod_cast h3

theorem cuadratica (h : p.1≤q.1) (i : q.1≤r.1) :
    (area p q r:ℝ) ≤ 142*S p q r + 5000*(perimetro p q r+1) := by
  have he : (TresPistas.borde p r:ℝ) ≤ 4 := by
    unfold TresPistas.borde
    exact_mod_cast (cota_U (gap p r) (offset (gap p r) p r)).2
  have eq : (gap r p:ℝ) = (gap p q:ℝ)+gap q r := by
    rw [gap_swap,adicion h i,Nat.cast_add]
  rw [producto h i]
  push_cast
  simp only [S,suma,perimetro,eq]
  linarith only [he,campo_le p q,campo_le q r,sq_nonneg ((gap p q:ℝ)-(gap q r:ℝ)),
    sq_nonneg ((gap p q:ℝ)+(gap q r:ℝ)),Nat.cast_nonneg (α:=ℝ) (gap p q),
    Nat.cast_nonneg (α:=ℝ) (gap q r)]

theorem cuadrada (p q r : Pt) : perimetro p q r ^2 ≤ 3*S p q r := by
  unfold perimetro S suma
  linarith only [sq_nonneg ((gap p q:ℝ)-(gap q r:ℝ)),sq_nonneg ((gap q r:ℝ)-(gap r p:ℝ)),
    sq_nonneg ((gap r p:ℝ)-(gap p q:ℝ))]

theorem cuarta (p q r : Pt) : S p q r ^2 ≤ 3*F p q r := by
  unfold S F suma
  linarith only [sq_nonneg ((gap p q:ℝ)^2-(gap q r:ℝ)^2),
    sq_nonneg ((gap q r:ℝ)^2-(gap r p:ℝ)^2),sq_nonneg ((gap r p:ℝ)^2-(gap p q:ℝ)^2)]

theorem salto4 (p q : Pt) :
    (gap (adv 0 p) (adv 0 q):ℝ)^4+(gap (adv 1 p) (adv 1 q):ℝ)^4 ≤
    2*(gap p q:ℝ)^4+12*(gap p q:ℝ)^2+2 := by
  rcases Nat.eq_zero_or_pos (gap p q) with h|h
  · have hb (b : ℕ) : gap (adv b p) (adv b q) ≤ 1 :=
      (gap_step p q b).1.trans (by omega)
    exact_mod_cast (show gap (adv 0 p) (adv 0 q)^4 + gap (adv 1 p) (adv 1 q)^4 ≤
      2*gap p q^4+12*gap p q^2+2 by
      have := Nat.pow_le_pow_left (hb 0) 4
      have := Nat.pow_le_pow_left (hb 1) 4
      simp only [one_pow] at *; omega)
  rcases dos_hijos h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
  · linarith only [sq_nonneg (gap p q:ℝ)]
  all_goals rw [Nat.cast_sub h]; push_cast; exact le_of_eq (by ring)

theorem cuarto_paso (p q r : Pt) :
    F (adv 0 p) (adv 0 q) (adv 0 r)+F (adv 1 p) (adv 1 q) (adv 1 r) ≤
      2*F p q r+12*S p q r+6 := by
  unfold F S suma
  linarith only [salto4 p q,salto4 q r,salto4 r p]

end
#print axioms reserva_le
#print axioms campo_le
#print axioms cuadratica
#print axioms cuadrada
#print axioms cuarta
#print axioms salto4
#print axioms cuarto_paso
end Listas
