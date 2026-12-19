import Meseta

/-!
  Todo color de densidad intermedia, estable por T a partir de cierta
  altura, origina una serie divergente de pérdidas por un hijo impar
  interior. Hay un bloque entero de color prefijado en la escala anterior.
-/
namespace Franja
open Finset Filter Auditoria CollatzLocal CollatzLocal.Narrow.TailDensity
open CollatzPosDens.Level.FixedTime
open scoped Classical
variable {F P : ℕ → Prop} {M D i : ℕ} {p : ℝ}

def Centro (D x : ℕ) := 3*x+(3*D+2)

def Salta (F : ℕ → Prop) (D x : ℕ) :=
  0<x ∧ (∀ j ≤ 2*D, F (x+j)) ∧ ¬F (Centro D x)

def imagen (P : ℕ → Prop) (e i : ℕ) := ∃ x, 0<x ∧ P x ∧ i=2*x+e

theorem serie_imagen (hs : Summable (costeQ P)) (e : ℕ) :
    Summable (costeQ (imagen P e)) := by
  have hi : Function.Injective (fun x => (2:ℕ)*x+e) := by intro a b h; dsimp at h; omega
  have hz (i : ℕ) (h : i ∉ Set.range (fun x => (2:ℕ)*x+e)) :
      costeQ (imagen P e) i = 0 := by
    refine ite_eq_right ?_
    rintro ⟨x,_,_,rfl⟩
    exact h ⟨x,rfl⟩
  apply (hi.summable_iff hz).mp
  refine Summable.of_nonneg_of_le (fun _ => coste_positivo _ _) ?_ hs
  intro x
  dsimp only [Function.comp_apply]
  by_cases h : imagen P e (2*x+e)
  · obtain ⟨y,hy,hp,he⟩ := h
    have a := hi he
    subst y
    simp only [costeQ,ite_eq_left (show imagen P e (2*x+e) from ⟨x,hy,hp,rfl⟩),
      hp,ite_true]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr (by omega))
  simpa only [costeQ,ite_eq_right h] using coste_positivo P x

theorem finito (m : ℕ) : Summable (costeQ (fun n => n<m)) := by
  refine (summable_zero (α:=ℝ) (β:=ℕ)).congr_atTop ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  simp [costeQ,not_lt.mpr hi]

theorem extrae (hf : After M F) (hi : M+4*D+2 ≤ i)
    (h : Pierde (Plana F (2*D)) i) :
    ∃ e ∈ range (4*D+2), imagen (Salta F D) e i := by
  obtain ⟨hp,hn⟩ := h
  unfold Plana at hn
  push Not at hn
  obtain ⟨j,hl,hu,hj⟩ := hn
  have ht : ¬F (tmap j) := fun a => hj ((hf j (by omega)).mp a)
  have ho : j%2=1 := by
    by_contra he
    rw [tmap,ite_eq_left (show j%2=0 by omega)] at ht
    exact ht (hp (j/2) (by omega) (by omega))
  let x := j/2-D
  have hx : 0<x := by unfold x; omega
  have eu : j=2*(x+D)+1 := by unfold x; omega
  have e1 : tmap j=Centro D x := by
    rw [tmap,ite_eq_right (by omega),Centro]
    omega
  refine ⟨i-2*x,mem_range.mpr (by omega),x,hx,⟨hx,?_,e1 ▸ ht⟩,by omega⟩
  intro t h
  exact hp _ (by omega) (by omega)

theorem interior (hf : After M F) (hp : Ceiling.CommonDensity F p)
    (h1 : 0<p) (h2 : p<1) (D : ℕ) :
    ¬ Summable (costeQ (Salta F D)) := by
  intro hs
  apply perdida h1 h2 (limite hf hp (2*D))
  refine suma_subconjunto ?_ (Fibras.serie_union (finito (M+4*D+2))
    (TresPistas.finita (range (4*D+2)) (serie_imagen hs)))
  intro i hi
  rcases lt_or_ge i (M+4*D+2) with h|h
  · exact .inl h
  exact .inr (extrae hf h hi)

#print axioms serie_imagen
#print axioms finito
#print axioms extrae
#print axioms interior
end Franja
