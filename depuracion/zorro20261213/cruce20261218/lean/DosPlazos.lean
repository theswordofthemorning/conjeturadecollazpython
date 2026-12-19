import Sublineal

/-!
  Las excepciones se descartan con su peso armónico. El margen puede
  sustituirse por cualquier fracción positiva fija del logaritmo.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}
open Filter Topology Auditoria Ritmo
variable {P Q : ℕ → Prop} {ε : ℝ}

theorem eventual (he : ∀ᶠ u in atTop, P u → Q u) (hq : Summable (costeQ Q)) :
    Summable (costeQ P) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  refine suma_subconjunto ?_ (Fibras.serie_union (Franja.finito n) hq)
  intro u hu
  exact or_iff_not_imp_left.mpr fun h => hn u (le_of_not_gt h) hu

theorem progresion (ha : 0<a) (b : ℕ) (h : Summable (costeQ P)) :
    Summable (costeQ (fun u => P (a*u+b))) := by
  have hi : Function.Injective (fun u => a*u+b) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel he)
  refine Summable.of_nonneg_of_le (coste_positivo _) ?_ ((h.comp_injective hi).mul_left
    ((a+b:ℕ):ℝ))
  intro u
  simp only [Function.comp_apply]
  by_cases e : P (a*u+b)
  · simp only [costeQ,e,ite_true]
    rcases Nat.eq_zero_or_pos u with hu|hu
    · simp [hu]; positivity
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_one]
    exact_mod_cast (show a*u+b ≤ (a+b)*u by
      rw [add_mul];exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _)
  simp [costeQ,e]

def Admitido (a b u : ℕ) := Reserva (holgura u) a b u (a*u+b)

theorem pagado (ha : 0<a) (b : ℕ) :
    Summable (costeQ (fun u => ¬ Admitido a b u)) := by
  refine eventual ?_ (progresion ha b Ritmo.serie)
  filter_upwards [reserva_fija ha b] with u hu
  exact fun h hf => h (hu hf)

def Corto (ε : ℝ) (u i : ℕ) := drop*i ≤ (1-ε)*Real.log u
def CortoC (ε : ℝ) (u i : ℕ) := speed*i ≤ (1-ε)*Real.log u

def Plazos (ε : ℝ) (u : ℕ) :=
  (∀ i, Corto ε u i → Temprano (holgura u) u i) ∧
  (∀ i, CortoC ε u i → TempranoC (holgura u) u i)

theorem plazos (he : 0<ε) : ∀ᶠ u in atTop, Plazos ε u := by
  filter_upwards [encaja he,sobra 0] with u hu hh
  constructor
  · intro i hi
    unfold Corto at hi
    unfold Temprano
    simp only [Nat.cast_zero] at hh
    linarith only [hi,hu,hh]
  intro i hi
  unfold CortoC at hi
  unfold TempranoC
  linarith only [hi,hu]

def Validado (ε : ℝ) (a b c d u : ℕ) :=
  Plazos ε u ∧ Admitido a b u ∧ Admitido c d u

theorem validos (he : 0<ε) (ha : 0<a) (hc : 0<c) (b d : ℕ) :
    Summable (costeQ (fun u => ¬ Validado ε a b c d u)) := by
  refine eventual ?_ (Fibras.serie_union (pagado ha b) (pagado hc d))
  filter_upwards [plazos he] with u hu
  intro h
  by_contra! e
  exact h ⟨hu,e⟩

def Modos (ε : ℝ) (a b c d u : ℕ) :=
  (∀ i j, Corto ε u i → Corto ε u j → advance (a*u+b) i = advance (c*u+d) j →
    Iguales a (a*u+b) i c (c*u+d) j) ∧
  (∀ i j, CortoC ε u i → CortoC ε u j → collatz^[i] (a*u+b) = collatz^[j] (c*u+d) →
    ∃ s t, Temprano (holgura u) u s ∧ Temprano (holgura u) u t ∧
      advance (a*u+b) s = advance (c*u+d) t ∧ Iguales a (a*u+b) s c (c*u+d) t ∧
      clock (a*u+b) s+j = clock (c*u+d) t+i)

theorem modos (he : 0<ε) (ha : 0<a) (hc : 0<c) (b d : ℕ) :
    Summable (costeQ (fun u => ¬Modos ε a b c d u)) := by
  refine suma_subconjunto ?_ (validos he ha hc b d)
  rintro u h ⟨hp,h1,h2⟩
  exact h ⟨fun i j hi hj => rigidez h1 h2 (hp.1 _ hi) (hp.1 _ hj),
    fun i j hi hj => simultaneas h1 h2 (hp.2 _ hi) (hp.2 _ hj)⟩

#print axioms eventual
#print axioms progresion
#print axioms pagado
#print axioms plazos
#print axioms validos
#print axioms modos
end RelojesLibres
