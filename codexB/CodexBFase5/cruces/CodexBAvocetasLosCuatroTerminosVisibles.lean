import CodexBAvocetasElTerminoQueSobrevive

/- Codex B · R1060 · Avocetas. Si los exponentes binarios se separan al menos dos a dos, ninguna subsuma se anula. Incluso sin la separación intermedia sobrevive el primer término. -/
namespace CodexBAvocetasLosCuatroTerminosVisibles
open CodexBAvocetasElDeterminantePequeno (det)
variable {X Y Z U D C P A L B V : ℤ} {a b m n p q r s : ℕ}
open CodexBAvocetasElTerminoQueSobrevive (Unidad Visible Sumas Nivel termino cubre primero)

theorem inicial (x : Nivel X 0) (y : Nivel Y m) (z : Nivel Z n) (u : Nivel U (n+m))
    (l : 2≤m) (h : m≤n) : Visible X Y Z U :=
  primero x (cubre y l (.inr rfl)) (cubre z (by omega) (.inr rfl))
    (cubre u (by omega) (.inr rfl))

theorem todos (x : Nivel X 0) (y : Nivel Y m) (z : Nivel Z n) (u : Nivel U (n+m))
    (l : 2≤m) (h : m+2≤n) :
    Visible X Y Z U ∧ Visible Y X Z U ∧ Visible Z X Y U ∧ Visible U X Y Z := by
  have f := inicial x y z u l (by omega)
  have g : Visible Y 0 Z U :=
    primero y (dvd_zero _) (cubre z h (.inr rfl)) (cubre u (by omega) (.inr rfl))
  have b : Visible Z 0 0 U :=
    primero z (dvd_zero _) (dvd_zero _) (cubre u (by omega) (.inr rfl))
  refine ⟨f,?_,?_,?_⟩
  · intro i j k a c d e
    rcases a with rfl|rfl
    · exact g _ _ _ (.inl rfl) c d e
    exact f _ _ _ (.inr rfl) c d (by omega)
  · intro i j k a c d e
    rcases a with rfl|rfl
    · rcases c with rfl|rfl
      · exact b _ _ _ (.inl rfl) (.inl rfl) d e
      exact g _ _ _ (.inl rfl) (.inr rfl) d (by omega)
    exact f _ _ _ c (.inr rfl) d (by omega)
  intro i j k a c d e
  rcases a with rfl|rfl
  · rcases c with rfl|rfl
    · rcases d with rfl|rfl
      · apply u.2
        rw [show U=0 by omega]
        exact dvd_zero _
      exact b _ _ _ (.inl rfl) (.inl rfl) (.inr rfl) (by omega)
    exact g _ _ _ (.inl rfl) d (.inr rfl) (by omega)
  exact f _ _ _ c d (.inr rfl) (by omega)

theorem maximo (a : Unidad X) (b : Unidad Y) (c : Unidad Z) (d : Unidad U)
    (h : Visible X Y Z U ∧ Visible Y X Z U ∧ Visible Z X Y U ∧ Visible U X Y Z)
    (s : Sumas C) (e : D=X+Y+Z+U) :
    let M := max (max |X| |Y|) (max |Z| |U|)
    M^31≤C*|D|^32 ∧ 0≤M ∧ |X|+|Y|+|Z|+|U|≤4*M := by
  subst D
  dsimp only
  have hx := s.2 _ _ _ _ a b c d h.1
  have hy := s.2 _ _ _ _ b a c d h.2.1
  have hz := s.2 _ _ _ _ c a b d h.2.2.1
  have hu := s.2 _ _ _ _ d a b c h.2.2.2
  rw [add_comm Y X] at hy
  rw [show Z+X+Y+U=X+Y+Z+U by omega] at hz
  rw [show U+X+Y+Z=X+Y+Z+U by omega] at hu
  exact ⟨by simp only [max_def];split_ifs <;> assumption,by have := abs_nonneg X;omega,by omega⟩

end CodexBAvocetasLosCuatroTerminosVisibles
#print axioms CodexBAvocetasLosCuatroTerminosVisibles.inicial
#print axioms CodexBAvocetasLosCuatroTerminosVisibles.todos
#print axioms CodexBAvocetasLosCuatroTerminosVisibles.maximo
