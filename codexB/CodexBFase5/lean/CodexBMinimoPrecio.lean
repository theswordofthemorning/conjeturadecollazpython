import CodexBListaRamas

/- Codex B · Reducción lineal de la lista de entradas. Usa solo el
   orden de precio. La escala auxiliar aparece en la prueba. -/
namespace CodexBMinimoPrecio
open CodexBListaRamas CodexBUmbralArbol CodexBPrecioTecho CodexBArbolCima
variable {b k p i x : ℕ}

abbrev Par := ℕ × ℕ

def preferido (a z : Par) : Par := if Mejora a.2 a.1 z.2 z.1 then z else a

def toma : List Par → Par
  | [] => (0,0)
  | z::l => l.foldl preferido z

def calcula (b k p : ℕ) := toma (lista b k p)

theorem reduce (f : Par → ℕ) (P : Par → Prop)
    (ord : ∀ a z, P a → P z → (f z<f a ↔ Mejora a.2 a.1 z.2 z.1))
    (l : List Par) (a : Par) (q : P a) (r : ∀ z∈l, P z) :
    let w := l.foldl preferido a
    P w ∧ f w≤f a ∧ ∀ z∈l, f w≤f z := by
  induction l generalizing a with
  | nil => simp [q]
  | cons y l ih =>
    have m : P y := r y (by simp)
    have t : P (preferido a y) ∧ f (preferido a y)≤f a ∧ f (preferido a y)≤f y := by
      unfold preferido
      split
      · rename_i e;exact ⟨m,((ord a y q m).mpr e).le,le_rfl⟩
      rename_i e;exact ⟨q,le_rfl,le_of_not_gt (mt (ord a y q m).mp e)⟩
    obtain ⟨g,h,u⟩ := ih _ t.1 (fun z w=>r z (List.mem_cons_of_mem _ w))
    rw [List.foldl_cons]
    refine ⟨g,h.trans t.2.1,?_⟩
    intro z e
    rcases List.mem_cons.mp e with rfl|s
    · exact h.trans t.2.2
    exact u z s

theorem correcto (s : ∃ i x, Cabeza b k p i x) :
    Cabeza b k p (calcula b k p).1 (calcula b k p).2 := by
  obtain ⟨i,x,h⟩ := s
  have m := mem_lista.mpr h.1
  let P : Par → Prop := fun z=>Rama b k p z.1 z.2
  let f : Par → ℕ := fun z=>F (b+1) (b+1) z.1 z.2
  have g : Grande b (b+1) (b+1) := ⟨by omega,by omega⟩
  have u (a z : Par) (q : P a) (r : P z) :
      f z<f a ↔ Mejora a.2 a.1 z.2 z.1 := g.orden (original q.1) (original r.1)
  have v : ∀ z∈lista b k p, P z := fun z r=>mem_lista.mp r
  have w : P (calcula b k p) ∧ ∀ z∈lista b k p, f (calcula b k p)≤f z := by
    unfold calcula
    cases e : lista b k p with
    | nil => simp [e] at m
    | cons y l =>
      rw [e] at v
      obtain ⟨r,a,h⟩ := reduce f P u l y (v y (by simp))
        (fun z t=>v z (List.mem_cons_of_mem _ t))
      rw [toma]
      refine ⟨r,?_⟩
      intro z t
      rcases List.mem_cons.mp t with rfl|d
      · exact a
      exact h z d
  refine ⟨w.1,?_⟩
  intro j y r d
  exact (w.2 (j,y) (mem_lista.mpr r)).not_gt ((u _ (j,y) w.1 r).mpr d)

end CodexBMinimoPrecio

#print axioms CodexBMinimoPrecio.correcto
