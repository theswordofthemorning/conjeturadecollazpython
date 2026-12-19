import Citas

/-!
  Un color que sólo se conserva desde m ya impide cada cita mientras
  los dos caminos permanecen suficientemente altos. Esto incluye los
  predicados de paso, que no son constantes en las clases completas.
-/
namespace RelojesLibres
open Finset CollatzLocal CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power
open scoped Classical
variable {a b c d x y u i j : ℕ} {M z P Q : ℝ}
variable {E : ℝ}
open Filter Topology Auditoria Ritmo
variable {P Q : ℕ → Prop} {ε : ℝ}
open Fuse Fuse.Linear TresPistas CollatzLocal.Narrow.TailDensity
variable {p q : Pt} {k m B : ℕ} {s : Finset Pt}

theorem fuerte (h : Reserva E a b u x) (he : (m:ℝ)≤E) (hi : Temprano E u i) :
    m ≤ advance x i := by
  have hs := h.alto hi i le_rfl
  have h1 := Real.add_one_le_exp (25*E)
  have h2 : 1 ≤ (i:ℝ)+1+b := by
    linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) b]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0≤2*Real.exp (25*E))
  exact_mod_cast (show (m:ℝ) ≤ advance x i by linarith only [hs,h1,h3,he,h.amplitud])

theorem color (hf : After m P) (h : Reserva E a b u x)
    (he : (m:ℝ)≤E) (hi : Temprano E u i) : P (advance x i) ↔ P x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hl := hasta hi (Nat.le_succ _)
    rw [Slide.add]
    exact (hf _ (fuerte h he hl)).trans (ih hl)

def Aparte (u x y : ℕ) :=
  (∀ i j, Temprano (holgura u) u i → Temprano (holgura u) u j →
    advance x i ≠ advance y j) ∧
  (∀ i j, TempranoC (holgura u) u i → TempranoC (holgura u) u j →
    collatz^[i] x ≠ collatz^[j] y)

def Tarde (ε : ℝ) (u x y : ℕ) :=
  (∀ i j, Corto ε u i → Corto ε u j → advance x i ≠ advance y j) ∧
  (∀ i j, CortoC ε u i → CortoC ε u j → collatz^[i] x ≠ collatz^[j] y)

theorem Aparte.tarde (h : Aparte u x y) (hu : Plazos ε u) : Tarde ε u x y :=
  ⟨fun _ _ hi hj => h.1 _ _ (hu.1 _ hi) (hu.1 _ hj),
   fun _ _ hi hj => h.2 _ _ (hu.2 _ hi) (hu.2 _ hj)⟩

theorem apartadas (hf : After m P) (he : (m:ℝ)≤holgura u)
    (h : Reserva (holgura u) a b u x) (g : Reserva (holgura u) c d u y)
    (hc : ¬(P x ↔ P y)) : Aparte u x y := by
  have h1 : ∀ i j, Temprano (holgura u) u i → Temprano (holgura u) u j →
      advance x i ≠ advance y j := by
    intro i j hi hj eq
    exact hc ((color hf h he hi).symm.trans (eq.symm ▸ color hf g he hj))
  refine ⟨h1,?_⟩
  intro i j hi hj eq
  obtain ⟨s,t,hs,ht,hst,_⟩ := simultaneas h g hi hj eq
  exact h1 _ _ hs ht hst

theorem binario : ∀ᶠ u : ℕ in atTop, Temprano (holgura u) u (rango u) := by
  filter_upwards [encaja (by norm_num : (0:ℝ)<1/2),eventually_gt_atTop (0:ℕ),sobra 0]
    with u hh hu hz
  have hi : 2*drop ≤ Real.log 2 := by linarith only [drop_range.2,Real.log_two_gt_d9]
  rw [Nat.cast_zero] at hz
  unfold Temprano
  linarith only [hh,hz,superior hu,mul_le_mul_of_nonneg_left hi
    (Nat.cast_nonneg (α:=ℝ) (rango u))]

structure Ventana (ε : ℝ) (m B : ℕ) (s : Finset Pt) (u : ℕ) : Prop where
  base : (m:ℝ)≤holgura u
  perfiles : ∀ p ∈ s, Firme u p
  fechas : Plazos ε u
  cabe : Temprano (holgura u) u (rango u)
  aspecto : Franja.Aspecto s 1 B u

theorem omite (he : 0<ε) (m B : ℕ) (s : Finset Pt) :
    Summable (costeQ (fun u => ¬ Ventana ε m B s u)) := by
  refine eventual ?_ (Fibras.serie_union (finita s fijo) (Franja.excepciones
    (by decide : 0<1) B s))
  filter_upwards [sobra m,plazos he,binario] with u hu hp hb
  intro h
  by_contra! g
  exact h ⟨hu,g.1,hp,hb,g.2⟩

#print axioms fuerte
#print axioms color
#print axioms Aparte.tarde
#print axioms apartadas
#print axioms binario
#print axioms omite
end RelojesLibres
