import CodexBCortePorPadre

/- Codex B · Consecuencia bajo la hipótesis explícita de F4-295.
   La hipótesis proporciona casillas enteras con esperas sin tope.
   El argumento nuevo conserva esas esperas entre mínimos de la red. -/
namespace CodexBResistentesDeLaRed
open CodexBArranque (P Padre)
open CodexBCortePorPadre
open CodexBRedPorPrimerCorte (minima)
open CodexBEnsayoDeCorte (permite)
open CodexBRelojSinCota (vista sufijo)
open CodexBRedesEn31483 (primera)
open Finset
variable {b r n t : ℕ} {s : ℕ × ℕ} {E : Finset (ℕ × ℕ)}

def casilla (b : ℕ) (s : ℕ × ℕ) (t : ℕ) := t%2^373=s.1 ∧ t%3^b=s.2
def espera (r b : ℕ) (s : ℕ × ℕ) :=
  ∀ n, ∃ t, casilla b s t ∧ ¬vista (P r t) n
def aguanta (r b : ℕ) (s : ℕ × ℕ) :=
  ∀ n, ∃ t, casilla b s t ∧ ¬vista (P r t) n ∧
    minima permite (P r t) ∧ primera (P r t)
noncomputable def excepciones (r b : ℕ) := libres r 373 ×ˢ range (3^b)

attribute [local irreducible] libres
set_option maxRecDepth 6000 in
set_option exponentiation.threshold 512 in
theorem retiene (p : Padre r) (a : espera r b s) (e : s∉excepciones r b) :
    aguanta r b s := by
  intro n
  obtain ⟨t,u,l⟩ := a (max n 389)
  have k : t%2^373∉libres r 373 := by
    intro h
    apply e
    rw [excepciones,mem_product,mem_range,←u.1,←u.2]
    exact ⟨h,Nat.mod_lt _ (by positivity)⟩
  have g : ¬vista (P r t) (16+373) := fun q=>l (sufijo q (le_max_right _ _))
  exact ⟨t,u,fun q=>l (sufijo q (le_max_left _ _)),entera p k g⟩

theorem dos_tercios (p : Padre r) (b : ℕ) :
    (3*10^9)*#(excepciones r b)<2*(2^373*3^b) := by
  have a := general p 373
  have h : (3*10^9)*(47^373*7020)<(1000*25^373)*(2*2^373) := by decide +kernel
  have c : (3*10^9)*#(libres r 373)<2*2^373 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=1000*25^373)
    rw [mul_left_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ a) h
  rw [excepciones,card_product,card_range,←mul_assoc,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right c (by positivity)

theorem hereda (p : Padre r) (a : ∀ s∈E, espera r b s) :
    ∃ F⊆E, (3*10^9)*#E < (3*10^9)*#F+2*(2^373*3^b) ∧ ∀ s∈F, aguanta r b s := by
  refine ⟨E \ excepciones r b,sdiff_subset,?_,?_⟩
  · have h : #E≤#(E \ excepciones r b)+#(excepciones r b) := card_le_card_sdiff_add_card
    have e := Nat.mul_le_mul_left (3*10^9) h
    rw [mul_add] at e
    exact lt_of_le_of_lt e (Nat.add_lt_add_left (dos_tercios p b) _)
  intro s h
  obtain ⟨u,e⟩ := mem_sdiff.mp h
  exact retiene p (a s u) e

theorem umbral (p : Padre r) (a : ∀ s∈E, espera r b s)
    (g : 101*(2^373*3^b)≤10^9*#E) :
    ∃ F⊆E, 100*(2^373*3^b)<10^9*#F ∧ ∀ s∈F, aguanta r b s := by
  obtain ⟨F,h,u,v⟩ := hereda p a
  refine ⟨F,h,?_,v⟩
  omega

end CodexBResistentesDeLaRed
#print axioms CodexBResistentesDeLaRed.retiene
#print axioms CodexBResistentesDeLaRed.dos_tercios
#print axioms CodexBResistentesDeLaRed.hereda
#print axioms CodexBResistentesDeLaRed.umbral
