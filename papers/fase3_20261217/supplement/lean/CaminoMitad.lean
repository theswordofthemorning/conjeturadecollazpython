/- Un camino orientado que agota sus dos extremos certifica la componente. -/
import AristasMitad
namespace CaminoMitad
open VecinasPrefijo TechoTerminal MinimosTecho AristasMitad FlechaLocal
variable {M x y z m : Nat}

inductive Camino (M : Nat) : Nat → Nat → Nat → Prop where
  | uno {a} : Vivo M a → Camino M a a a
  | unir {a b c d u v} : Camino M a b u → Paso M b c → Camino M c d v →
      Camino M a d (min u v)

def Contiene (M x y m : Nat) (C : Nat → Prop) : Prop :=
  C x ∧ C y ∧ C m ∧ ∀ a, C a →
    Vivo M a ∧ Red M x a ∧ m≤a ∧
    (∀ b, Paso M b a → a=x ∨ C b) ∧ (∀ b, Paso M a b → a=y ∨ C b)

theorem lista (h : Camino M x y m) : ∃ C, Contiene M x y m C := by
  induction h with
  | @uno a v =>
    refine ⟨fun t => t=a, rfl,rfl,rfl,?_⟩
    rintro t rfl
    exact ⟨v,.base (by have := v.1; omega) v.2.1,Nat.le_refl _,
      fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩
  | @unir a b c d u v _ p _ i j =>
    obtain ⟨C,ca,cb,cu,f⟩ := i
    obtain ⟨D,dc,dd,dv,g⟩ := j
    refine ⟨fun t => C t ∨ D t, Or.inl ca, Or.inr dd, ?_, ?_⟩
    · rcases Nat.le_total u v with e|e
      · rw [show min u v=u by omega]
        exact Or.inl cu
      rw [show min u v=v by omega]
      exact Or.inr dv
    intro t h
    rcases h with h|h
    · obtain ⟨w,r,l,s,q⟩ := f t h
      refine ⟨w,r,by omega,fun k e => ?_,fun k e => ?_⟩
      · exact (s k e).imp_right Or.inl
      rcases q k e with rfl|o
      · rw [salida w e p]
        exact Or.inr (Or.inr dc)
      exact Or.inr (Or.inl o)
    obtain ⟨w,r,l,s,q⟩ := g t h
    refine ⟨w,.unir (f b cb).2.1 (.unir (red p) r),by omega,fun k e => ?_,
      fun k e => (q k e).imp_right Or.inr⟩
    rcases s k e with rfl|o
    · rw [entrada e p]
      exact Or.inr (Or.inl cb)
    exact Or.inr (Or.inr o)

theorem cerrado {C : Nat → Prop} (h : Contiene M x y m C)
    (e : ∀ a, ¬Paso M a x) (f : ∀ b, ¬Paso M y b)
    {a b : Nat} (r : Red M a b) : C a ↔ C b := by
  have w : ∀ u v, C u → (Baja u v ∨ (v≤M ∧ Baja v u)) → C v := by
    intro u v d p
    obtain ⟨g,_,_,i,j⟩ := h.2.2.2 u d
    rcases vecina g p with q|q
    · exact (j v q).resolve_left (fun t => f v (t ▸ q))
    exact (i v q).resolve_left (fun t => e v (t ▸ q))
  induction r with
  | base => exact Iff.rfl
  | baja _ l p => exact ⟨fun d => w _ _ d (Or.inl p),fun d => w _ _ d (Or.inr ⟨l,p⟩)⟩
  | vuelta _ i => exact i.symm
  | unir _ _ i j => exact i.trans j

theorem minimo (p : Camino M x y m) (e : ∀ a, ¬Paso M a x) (f : ∀ b, ¬Paso M y b) :
    Menor M x m ∧ Menor M y m ∧ M<2*m := by
  obtain ⟨C,h⟩ := lista p
  have v := h.2.2.2 m h.2.2.1
  have g : ∀ a, Red M m a → m≤a := fun a r =>
    (h.2.2.2 a ((cerrado h e f r).mp h.2.2.1)).2.2.1
  exact ⟨⟨v.2.1,g⟩,⟨.unir (.vuelta (h.2.2.2 y h.2.1).2.1) v.2.1,g⟩,v.1.1⟩

end CaminoMitad
#print axioms CaminoMitad.lista
#print axioms CaminoMitad.cerrado
#print axioms CaminoMitad.minimo
