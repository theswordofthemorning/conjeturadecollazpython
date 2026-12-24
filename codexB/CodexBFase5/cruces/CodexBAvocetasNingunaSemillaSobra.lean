import CodexBAvocetasLasCientoDiezSemillas

/- Codex B · R806 · Avocetas. Las 110 semillas dan columnas válidas. No hay solapamiento entre códigos y la parametrización es inyectiva en fecha e índice. -/
namespace CodexBAvocetasNingunaSemillaSobra
open CodexBAvocetasElCodigoCompletoDeLosDosImpares (Codigo par todas inyectivo)
open CodexBAvocetasDosSemillasDePotencias (indice potencia)
open CodexBAvocetasLasCientoDiezSemillas (Generada exacta alcanza)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja)
open CodexBAvocetasTresFirmasEnUnaFecha (equiv rango_tres)
open CodexBAvocetasCuentaDeUnaFibra (grupo primero disjuntos)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasCuatroPorImpar (ceros)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

abbrev Clave := (Bool × ℕ) ⊕ Codigo
def salida : Clave → ℕ × ℕ
  | .inl (false,t) => (6*t+1,indice t)
  | .inl (true,t) => (6*t+2,indice t)
  | .inr z => ((par z).1+2,(par z).2)

theorem imagen (d i : ℕ) : Generada d i ↔ ∃ k, salida k=(d,i) := by
  constructor
  · rintro (⟨t,rfl|rfl,rfl⟩|⟨z,rfl,rfl⟩)
    · exact ⟨.inl (false,t),rfl⟩
    · exact ⟨.inl (true,t),rfl⟩
    exact ⟨.inr z,rfl⟩
  rintro ⟨(⟨_|_,t⟩|z),e⟩
  all_goals simp only [salida,Prod.mk.injEq] at e
  · exact Or.inl ⟨t,Or.inl e.1.symm,e.2.symm⟩
  · exact Or.inl ⟨t,Or.inr e.1.symm,e.2.symm⟩
  exact Or.inr ⟨z,e.1.symm,e.2.symm⟩

theorem cabe {d i : ℕ} (h : Generada d i) : i<2^d ∧ Empareja d i := by
  suffices l : i<2^d from ⟨l,alcanza l h⟩
  rcases d with _|(_|j)
  · rcases h with ⟨t,l,_⟩|⟨z,l,_⟩ <;> omega
  · rcases h with ⟨t,l,r⟩|⟨z,l,_⟩
    · rw [r,show t=0 by omega]
      decide
    omega
  exact rango_tres ((equiv ..).mpr ((exacta ..).mpr h))

theorem separados (b : Bool) (t : ℕ) (z : Codigo) : salida (.inl (b,t))≠salida (.inr z) := by
  intro h
  have y := (potencia (indice t) (6*t+3)).mpr ⟨t,rfl,rfl⟩
  have w : (par z).2∈grupo (par z).1 2 152 := (todas ..).mpr ⟨z,rfl⟩
  have u : ∃ a, (par z).2∈grupo (par z).1 0 a := by
    cases b <;> simp only [salida,Prod.mk.injEq] at h
    · refine ⟨8,(primero ..).mpr ?_⟩
      rw [←h.2,y,show 6*t+3=(par z).1+1+3 by omega,pow_add _ _ 3]
      exact ceros ..
    refine ⟨4,(primero ..).mpr ?_⟩
    rw [←h.2,y,show 6*t+3=(par z).1+1+2 by omega,pow_add _ _ 2]
    exact ceros ..
  obtain ⟨a,x⟩ := u
  exact (Finset.disjoint_left.mp (disjuntos (by decide : 0≠2))) x w

theorem unico : Function.Injective salida := by
  rintro (⟨b,t⟩|z) (⟨c,u⟩|v) h
  · cases b <;> cases c <;> simp only [salida,Prod.mk.injEq] at h <;> rw [show t=u by omega]
    all_goals first | rfl | omega
  · exact False.elim (separados b t v h)
  · exact False.elim (separados c u z h.symm)
  simp only [salida,Prod.mk.injEq] at h
  exact congrArg Sum.inr (inyectivo (Prod.ext (by omega) h.2))

end CodexBAvocetasNingunaSemillaSobra
#print axioms CodexBAvocetasNingunaSemillaSobra.imagen
#print axioms CodexBAvocetasNingunaSemillaSobra.cabe
#print axioms CodexBAvocetasNingunaSemillaSobra.separados
#print axioms CodexBAvocetasNingunaSemillaSobra.unico
