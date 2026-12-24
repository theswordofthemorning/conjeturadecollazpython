import CodexBAvocetasColeccionesDeRestosDistintos

/- Codex B · R1512 · Avocetas. Se pueden distinguir simultáneamente los restos de cualquier colección finita con un solo intervalo finito de partes altas positivas. -/
namespace CodexBAvocetasUnaVentanaDistingueLasRespuestas
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosRestosDeUnLectorFinito (Finito)
open CodexBAvocetasLaCotaDelLectorConHuecos (valores acepta)
open CodexBAvocetasNingunNucleoFinito (no_finito)
open Finset
variable {a b d i j k m n p q r s t x y z B K L M N Q : ℕ}
variable {f₀ g₀ : ℕ → Prop} {R₀ S₀ : Finset (ℕ → Prop)}
open CodexBAvocetasLasConsultasConParteAltaPositiva (Caben finito no_caben corta)
open CodexBAvocetasLosRestosAlLeerDesdeLasUnidades (Bajas)
open CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor (Altas)
open CodexBAvocetasLasDosDireccionesDelLector (Lee catalogo)
open CodexBAvocetasColeccionesDeRestosDistintos (Resto grande cero)

theorem uniforme {α : Type} {P : α → ℕ → Prop} {S : Finset α}
    (h : ∀a∈S,∃n,P a n) :
    ∃N,∀a∈S,∃n<N,P a n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨n,t⟩ := h x (mem_insert_self ..)
    obtain ⟨N,l⟩ := ih (fun _ m=>h _ (mem_insert_of_mem m))
    refine ⟨N+n+1,fun a u=>?_⟩
    rcases mem_insert.mp u with rfl|r
    · exact ⟨n,by omega,t⟩
    obtain ⟨m,k,c⟩ := l _ r
    exact ⟨m,by omega,c⟩

def Distingue (R : Finset (ℕ → Prop)) (Q : ℕ) :=
  ∀f∈R,∀g∈R,(∀x,0<x → x<Q → (f x ↔ g x)) → f=g

theorem distingue (t : ∀f∈R₀,Resto b f₀ f) :
    ∃Q,Distingue R₀ Q := by
  classical
  let P := fun a : (ℕ → Prop) × (ℕ → Prop)=>fun x=> (a.1 x ↔ a.2 x) → a.1=a.2
  have v : ∀a∈R₀ ×ˢ R₀,∃x,P a x := by
    rintro ⟨f,g⟩ _
    by_contra! l
    have q : f=g := by
      funext x
      exact propext (Classical.byContradiction fun h=>l x (fun u=>False.elim (h u)))
    exact l 0 (fun _=>q)
  obtain ⟨Q,l⟩ := uniforme v
  refine ⟨Q,fun f a g c u=>?_⟩
  obtain ⟨x,j,k⟩ := l (f,g) (mem_product.mpr ⟨a,c⟩)
  apply k
  rcases Nat.eq_zero_or_pos x with w|w
  · rw [w]
    exact iff_of_false (cero (t _ a)) (cero (t _ c))
  exact u _ w j

end CodexBAvocetasUnaVentanaDistingueLasRespuestas
#print axioms CodexBAvocetasUnaVentanaDistingueLasRespuestas.uniforme
#print axioms CodexBAvocetasUnaVentanaDistingueLasRespuestas.distingue
