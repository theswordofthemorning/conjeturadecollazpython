import CodexBOrdenPorPendientes

/- Codex B · Isomorfismo simultáneo de todos los viajeros de una
   componente finita. Cada pareja de posiciones conserva el orden
   y cualquier lista de piezas en ambas direcciones. -/
namespace CodexBCopiaDeUnGrupo
open CodexBTextoDeUves CodexBAlturaDeUnGrupo
open CodexBPerfilDeUnGrupo (Mismo)
open CodexBParejasDelGrupo (Par corresponde entero rev origen arbol unico todas)
open CodexBDilatacionDeUnGrupo (copia posicion perfil pareja mas_lejos)
open CodexBOrdenDeTodoElGrupo (orden)
open CodexBRedDeOmar CodexBComponenteIlimitada
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {z w x y h k : ℕ} {L : List Pieza}

noncomputable def imagen (z w x : ℕ) : ℕ :=
  if e : ∃ y, Par z w x y then Classical.choose e else x

theorem da (p : Mismo z w) (a : terminal z) (u : x∈grupo z) :
    Par z w x (imagen z w x) := by
  have g := (corresponde p a u).exists
  rw [imagen,dite_eq_left g]
  exact Classical.choose_spec g

theorem lados (p : Mismo z w) (a : terminal z) :
    Set.BijOn (imagen z w) (grupo z) (grupo w) := by
  have b := p.final.mp a
  refine ⟨fun _ u=>(entero b).mpr (origen (da p a u)).2,?_,?_⟩
  · intro x ux y uy e
    have h := rev (da p a ux)
    rw [e] at h
    exact unico h (rev (da p a uy))
  intro y uy
  obtain ⟨x,t,_⟩ := corresponde (CodexBParejasDelGrupo.simetrica p) b uy
  have u : x∈grupo z := (entero a).mpr (origen t).2
  exact ⟨x,u,unico (da p a u) (rev t)⟩

theorem conserva (p : Mismo z w) (a : terminal z) (u : x∈grupo z) (v : y∈grupo z) :
    imagen z w x%589824=x%589824 ∧
    (imagen z w x < imagen z w y ↔ x<y) ∧
    ∀ L, lee L (imagen z w x) (imagen z w y) ↔ lee L x y :=
  ⟨(arbol p (da p a u)).symm,(orden (da p a u) (da p a v)).symm,
    fun _=>(todas (da p a u) (da p a v) _).symm⟩

theorem minima (p : Mismo z w) (a : terminal z) (u : x∈grupo z) :
    Minima (imagen z w x) ↔ Minima x := by
  have b := lados p a
  have f := b.mapsTo u
  constructor
  · intro t y g
    have v : y∈grupo z := transitiva u g
    by_contra! l
    exact ((conserva p a v u).2.1.mpr l).not_ge (t _ (transitiva (simetrica f) (b.mapsTo v)))
  intro t y g
  obtain ⟨q,v,rfl⟩ := b.surjOn (show y∈grupo w from transitiva f g)
  by_contra! l
  exact ((conserva p a v u).2.1.mp l).not_ge (t q (transitiva (simetrica u) v))

theorem formula (t : tope h z) (a : terminal z) (e : lee L x z) (k : ℕ) :
    imagen z (copia h k z) x=posicion h k x L := by
  have u : x∈grupo z := (entero a).mpr ⟨_,CodexBRutaAbierta.abre e⟩
  exact unico (da (perfil t k) a u) (pareja t e k)

theorem separa (t : tope h z) (a : terminal z) (k : ℕ) (u : y∈grupo (copia h k z)) : k≤y := by
  obtain ⟨x,v,rfl⟩ := (lados (perfil t k) a).surjOn u
  exact (Nat.le_add_left _ _).trans (mas_lejos t (da (perfil t k) a v))

end CodexBCopiaDeUnGrupo
#print axioms CodexBCopiaDeUnGrupo.lados
#print axioms CodexBCopiaDeUnGrupo.conserva
#print axioms CodexBCopiaDeUnGrupo.minima
#print axioms CodexBCopiaDeUnGrupo.formula
#print axioms CodexBCopiaDeUnGrupo.separa
