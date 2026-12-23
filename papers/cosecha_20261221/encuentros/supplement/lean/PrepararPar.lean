import RachaPar

/- El mismo prefijo de paridades sirve para todos los visitantes de
   una colección, siempre que sólo queden finitos bajo el umbral. -/
namespace VentajaPar
open Set

theorem uniforme {A : Type} {S : Set A} (h : S.Finite) (P : A → ℕ → Prop)
    (p : ∀ s ∈ S, ∃ i, ∀ j≥i, P s j) :
    ∃ i, ∀ j≥i, ∀ s ∈ S, P s j := by
  classical
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a u _ _ ih =>
    obtain ⟨i,b⟩ := ih (fun s l => p s (mem_insert_of_mem a l))
    obtain ⟨k,d⟩ := p a (mem_insert _ _)
    refine ⟨max i k,?_⟩
    intro j e s hs
    rcases mem_insert_iff.mp hs with rfl|r
    · exact d j (by omega)
    · exact b j (by omega) s r

def preparar (J L : ℕ) (s : Par) := racha L (cero (racha J s))

theorem comun {S : Set Par} (G : ℤ) (h : ∀ s ∈ S, dentro s)
    (p : {s ∈ S | s.g ≤ G}.Finite) (minimo : ℕ) :
    ∃ J ≥ minimo, ∃ L ≥ minimo, ∀ s ∈ S,
      G ≤ (preparar J L s).g ∧ s.g-1 ≤ (preparar J L s).g := by
  have a := uniforme p (fun s j => G+1 ≤ (racha j s).g ∨ (racha j s).d=0)
    (fun s _ => hasta s G)
  obtain ⟨j,q⟩ := a
  let J := max j minimo
  have c (s : Par) (e : s ∈ S) :
      G+1 ≤ (racha J s).g ∨ alto (cero (racha J s)) := by
    by_cases u : s.g ≤ G
    · rcases q J (le_max_left _ _) s ⟨e,u⟩ with b|b
      · exact .inl b
      · exact .inr (estacion (conserva_racha (h s e) J) b).2.2
    have t := avanza s J
    omega
  have d (s : Par) (e : s ∈ S) : ∃ l, ∀ L≥l, G ≤ (preparar J L s).g := by
    rcases c s e with b|b
    · refine ⟨0,?_⟩
      intro L _
      unfold preparar
      exact le_trans (by have := baja (racha J s);omega) (avanza _ L)
    · exact suficiente G b
  obtain ⟨l,r⟩ := uniforme p (fun s L => G ≤ (preparar J L s).g)
    (fun s e => d s e.1)
  let L := max l minimo
  refine ⟨J,le_max_right _ _,L,le_max_right _ _,?_⟩
  intro s e
  have g : s.g-1 ≤ (preparar J L s).g := by
    have t := avanza s J
    have u := baja (racha J s)
    unfold preparar
    exact le_trans (by omega : s.g-1 ≤ (cero (racha J s)).g) (avanza _ L)
  refine ⟨?_,g⟩
  by_cases t : s.g ≤ G
  · exact r L (le_max_left _ _) s ⟨e,t⟩
  omega

#print axioms VentajaPar.uniforme
#print axioms VentajaPar.comun
end VentajaPar
