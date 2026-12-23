import CodexBRegistroDeUnaRuta

/- Codex B · Dado el tiempo, dos orígenes distintos no comparten
   extremo. Por ello los errores de una tabla se pueden contar una
   sola vez, aun sumando todas las escrituras de ese tiempo. -/
namespace CodexBDatosDeUnaRuta
open Filter Finset CodexBRegistroDeUnaRuta CodexBTextoDeUves
open CodexBDatosPeriodicos CodexBPeriodicas
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {α : Type} {f g : ℕ → α} {ε : ℝ}

theorem cuenta_fallos (f g : ℕ → α) (s : Sentido) (n N : ℕ) :
    cuenta (dif (mira s n f) (mira s n g)) N ≤ cuenta (dif f g) (2^(14*n)*N) := by
  let S := (range N).filter (dif (mira s n f) (mira s n g))
  let T := (range (2^(14*n)*N)).filter (dif f g)
  have testigo (x : S) : ∃ y : T, ∃ L, largo L=n ∧ recorre s L x.val y.val := by
    obtain ⟨b,t⟩ := mem_filter.mp x.property
    obtain ⟨L,y,e,r,v⟩ := cambia t
    have u := alcance r
    rw [e] at u
    exact ⟨⟨y,mem_filter.mpr ⟨mem_range.mpr (u.trans_lt
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp b) (by positivity))),v⟩⟩,L,e,r⟩
  choose F q using testigo
  have j : Function.Injective F := by
    intro x z e
    obtain ⟨L,a,b⟩ := q x
    obtain ⟨K,c,d⟩ := q z
    rw [e] at b
    exact Subtype.ext (inyecta (a.trans c.symm) b d)
  exact card_le_card_of_injective j

theorem propaga (s : Sentido) (n : ℕ) (p : Ajuste f g (ε/2^(14*n))) :
    Ajuste (mira s n f) (mira s n g) ε := by
  obtain ⟨b,h⟩ := eventually_atTop.mp p
  refine (eventually_ge_atTop b).mono (fun N t=>?_)
  have l := h (2^(14*n)*N) (t.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,div_mul_cancel₀ _ (by positivity)] at l
  exact le_trans (Nat.cast_le.mpr (cuenta_fallos f g s n N)) l

theorem nivel (p : Aproximable f) (s : Sentido) (n : ℕ) :
    Aproximable (mira s n f) := by
  intro ε h
  obtain ⟨m,g,a,b,c⟩ := p (ε/2^(14*n)) (by positivity)
  exact ⟨_,_,Nat.mul_pos (positivo _ _) a,tabla b s n,propaga s n c⟩

end CodexBDatosDeUnaRuta

#print axioms CodexBDatosDeUnaRuta.cuenta_fallos
#print axioms CodexBDatosDeUnaRuta.propaga
#print axioms CodexBDatosDeUnaRuta.nivel
