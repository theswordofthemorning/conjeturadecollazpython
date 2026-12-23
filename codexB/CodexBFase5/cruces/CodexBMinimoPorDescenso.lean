import CodexBEncuentroDieciseis

/- Codex B · Si los dos vecinos menores de cada viajero siempre
   se tocan, todas las elecciones de descenso dan el mismo mínimo.
   Las cadenas no tienen una cota prefijada de longitud. -/
namespace CodexBMinimoPorDescenso
open CodexBEncuentroDieciseis
variable {x y z w : ℕ}

def juntos := ∀ {a b c}, baja a b → baja a c → b≠c → tocan b c

inductive termina : ℕ → ℕ → Prop where
  | fin {a} : final a → termina a a
  | paso {a b c} : baja a b → termina b c → termina a c

theorem existe (x : ℕ) : ∃ y, termina x y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases a : final x
    · exact ⟨x,.fin a⟩
    simp only [final,not_forall,not_not] at a
    obtain ⟨y,g⟩ := a
    obtain ⟨z,q⟩ := ih y g.1
    exact ⟨z,.paso g q⟩

theorem baja_hasta (q : termina x y) : y≤x ∧ misma x y ∧ final y := by
  induction q with
  | fin a => exact ⟨le_rfl,.refl _,a⟩
  | paso h _ ih => exact ⟨ih.1.trans h.1.le,.trans _ _ _ (.rel _ _ h.2) ih.2.1,ih.2.2⟩

theorem unico (u : juntos) (a : termina x y) (b : termina x z) : y=z := by
  induction x using Nat.strong_induction_on generalizing y z with
  | h x ih =>
    cases a with
    | fin p =>
      cases b with
      | fin => rfl
      | paso e => exact False.elim (p _ e)
    | @paso _ v _ p f =>
      cases b with
      | fin e => exact False.elim (e _ p)
      | @paso _ w _ q g =>
        rcases lt_trichotomy v w with l|l|l
        · exact ih w q.1 (.paso ⟨l,u q p l.ne'⟩ f) g
        · subst w
          exact ih v p.1 f g
        exact ih v p.1 f (.paso ⟨l,u p q l.ne'⟩ g)

theorem conserva (u : juntos) (e : misma x y) (a : termina x z) (b : termina y w) : z=w := by
  induction e generalizing z w with
  | rel x y h =>
    rcases lt_trichotomy x y with l|l|l
    · exact unico u (.paso ⟨l,intercambia h⟩ a) b
    · subst y
      exact unico u a b
    exact unico u a (.paso ⟨l,h⟩ b)
  | refl => exact unico u a b
  | symm _ _ _ ih => exact (ih b a).symm
  | trans _ v _ _ _ ih ig =>
    obtain ⟨r,g⟩ := existe v
    exact (ih a g).trans (ig g b)

theorem es_minimo (u : juntos) (a : termina x y) : minima y := by
  intro z h
  obtain ⟨w,g⟩ := existe z
  rw [conserva u h (.fin (baja_hasta a).2.2) g]
  exact (baja_hasta g).1

theorem criterio (u : juntos) : minima x ↔ final x :=
  ⟨cierto,fun h=>es_minimo u (.fin h)⟩

theorem por_raiz (u : juntos) (a : termina x z) (b : termina y w) :
    misma x y ↔ z=w := by
  refine ⟨fun t=>conserva u t a b,?_⟩
  rintro rfl
  exact .trans _ _ _ (baja_hasta a).2.1 (.symm _ _ (baja_hasta b).2.1)

end CodexBMinimoPorDescenso
#print axioms CodexBMinimoPorDescenso.existe
#print axioms CodexBMinimoPorDescenso.unico
#print axioms CodexBMinimoPorDescenso.criterio
#print axioms CodexBMinimoPorDescenso.por_raiz
