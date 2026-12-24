import CodexBAvocetasUnaVentanaDistingueLasRespuestas

/- Codex B · R1513 · Avocetas. Una sola ventana de enteros obliga a todo catálogo que acierte en ella a incluir tantas respuestas como restos elegidos. -/
namespace CodexBAvocetasLaLongitudQueExigeUnCatalogo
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
open CodexBAvocetasUnaVentanaDistingueLasRespuestas (uniforme Distingue distingue)

def Acierta (F G : ℕ → Prop) (N : ℕ) :=
  ∀n,0<n → n<N → (F n ↔ G n)

theorem ventana (p : 0<b) (t : ∀f∈R₀,Resto b f₀ f) (Q : ℕ) :
    ∃N,∀g₀ : ℕ → Prop,Acierta f₀ g₀ N → ∀f∈R₀,∃k r,r<b^k ∧
      ∀x,0<x → x<Q → (f x ↔ g₀ (b^k*x+r)) := by
  let P := fun f : ℕ → Prop=>fun m=>∃k r,r<b^k ∧ m=b^k*Q+r ∧
    f=corta (fun x=>f₀ (b^k*x+r))
  have u : ∀f∈R₀,∃m,P f m := by
    intro f a
    obtain ⟨k,r,h,v⟩ := t f a
    exact ⟨_,k,r,h,rfl,v⟩
  obtain ⟨N,q⟩ := uniforme u
  refine ⟨N,fun G a f l=>?_⟩
  obtain ⟨m,u,k,r,h,rfl,rfl⟩ := q f l
  refine ⟨k,r,h,fun x w j=>?_⟩
  have g : b^k*x+r<N :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ j.le) _).trans_lt u
  simpa [corta,w] using a _ (by positivity) g

theorem cota (q : Distingue R₀ Q)
    (a : ∀f∈R₀,∃g∈S₀,Acierta f g Q) : R₀.card≤S₀.card := by
  classical
  choose! g l h using a
  have u : Set.InjOn g ↑R₀ := by
    intro f v k w e
    refine q f v k w (fun n p t=>?_ )
    have m := h f v n p t
    rw [e] at m
    exact m.trans (h k w n p t).symm
  rw [←card_image_of_injOn u]
  exact card_le_card (image_subset_iff.mpr (fun f v=>l f v))

end CodexBAvocetasLaLongitudQueExigeUnCatalogo
#print axioms CodexBAvocetasLaLongitudQueExigeUnCatalogo.ventana
#print axioms CodexBAvocetasLaLongitudQueExigeUnCatalogo.cota
