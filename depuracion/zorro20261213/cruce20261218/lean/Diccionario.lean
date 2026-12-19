import Level.Count.Forecast.BudgetBound

/-!
  Comprobación de una familia de polígonos con la prueba checked_cube
  de Banthia. Los enteros son datos. La verificación se hace en el kernel.
-/
namespace Ratón.Flexible
open CollatzLocal.Narrow

def fragmento (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (a+n) && fragmento f a n

def Tramo (f : ℕ → Bool) (a n : ℕ) : Prop := ∀ i, a ≤ i → i < a+n → f i = true

theorem comprueba {f : ℕ → Bool} {a n : ℕ}
    (h : fragmento f a n = true) : Tramo f a n := by
  induction n with
  | zero => intro i _ _; omega
  | succ n ih =>
    rw [fragmento, Bool.and_eq_true] at h
    intro i hi hh
    rcases lt_or_eq_of_le (show i ≤ a+n by omega) with e|rfl
    · exact ih h.2 i hi e
    exact h.1

theorem enlaza {f : ℕ → Bool} {a n m : ℕ}
    (x : Tramo f a n) (y : Tramo f (a+n) m) : Tramo f a (n+m) := by
  intro i hi hh
  rcases lt_or_ge i (a+n) with h|h
  · exact x _ hi h
  exact y _ h (by omega)

def parte (v i b : ℕ) := (v >>> i) &&& ((1 <<< b)-1)
def num (dic D : ℕ) := parte dic (20*D) 10
def dif (dic D : ℕ) := parte dic (20*D+10) 10

def poligono (dic D : ℕ) :=
  (num dic D == 0) || cubeCheck (D-91) 8 (num dic D) (dif dic D)

def Cubos (dic : ℕ) : Prop :=
  ∀ D, 183 ≤ D → D ≤ 500 → 0 < num dic D → CubeGain (D-91) 8 (num dic D) (dif dic D)

theorem cubos {dic : ℕ} (h : Tramo (poligono dic) 183 318) : Cubos dic := by
  intro D hd hu hs
  have he := h D hd (by omega)
  rw [poligono,Bool.or_eq_true,beq_iff_eq] at he
  intro b e c
  exact checked_cube (he.resolve_left (by omega))

#print axioms comprueba
#print axioms enlaza
#print axioms cubos
end Ratón.Flexible
