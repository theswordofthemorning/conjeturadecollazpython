import CodexBAvocetasNingunNucleoFinito

/- Codex B · R1507 · Avocetas. Si hay un catálogo finito de respuestas para los prefijos positivos, basta añadir los dos posibles valores en cero para obtener un núcleo finito. -/
namespace CodexBAvocetasLasConsultasConParteAltaPositiva
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosRestosDeUnLectorFinito (Finito)
open CodexBAvocetasLaCotaDelLectorConHuecos (valores acepta)
open CodexBAvocetasNingunNucleoFinito (no_finito)
open Finset
variable {a b d i j k m n p q r s t x y z B K L M N Q : ℕ}
variable {f₀ g₀ : ℕ → Prop} {R₀ S₀ : Finset (ℕ → Prop)}

def Caben (b : ℕ) (F : ℕ → Prop) (s : ℕ) :=
  ∃R : Finset (ℕ → Prop),R.card≤s ∧ ∀k r,r<b^k →
    ∃f∈R,∀x>0,f x ↔ F (b^k*x+r)

def corta (f : ℕ → Prop) (x : ℕ) := 0<x ∧ f x
def suma (f : ℕ → Prop) (x : ℕ) := x=0 ∨ f x

theorem finito (h : Caben b f₀ s) : Finito b f₀ := by
  classical
  obtain ⟨R,_,t⟩ := h
  refine ⟨R.image corta ∪ R.image suma,fun k r a=>?_⟩
  obtain ⟨f,l,g⟩ := t k r a
  by_cases u : f₀ r
  · apply mem_union_right
    refine mem_image.mpr ⟨f,l,?_⟩
    funext x
    apply propext
    rcases Nat.eq_zero_or_pos x with e|e
    · simp [suma,e,u]
    simpa [suma,e.ne'] using g x e
  apply mem_union_left
  refine mem_image.mpr ⟨f,l,?_⟩
  funext x
  apply propext
  rcases Nat.eq_zero_or_pos x with e|e
  · simp [corta,e,u]
  simpa [corta,e] using g x e

theorem no_caben (p : 1<b) (a : 0<d) (s : ℕ) : ¬Caben b (Solo d) s :=
  fun h=>no_finito p a (fun _ _=>Iff.rfl) (finito h)

end CodexBAvocetasLasConsultasConParteAltaPositiva
#print axioms CodexBAvocetasLasConsultasConParteAltaPositiva.finito
#print axioms CodexBAvocetasLasConsultasConParteAltaPositiva.no_caben
