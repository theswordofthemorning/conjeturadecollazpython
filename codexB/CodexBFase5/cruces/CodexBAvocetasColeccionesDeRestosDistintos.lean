import CodexBAvocetasLasDosDireccionesDelLector

/- Codex B · R1511 · Avocetas. La infinitud del núcleo proporciona tantas consultas distintas como se quiera incluso fijando como falsa la respuesta de cada una en cero. -/
namespace CodexBAvocetasColeccionesDeRestosDistintos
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

def Resto (b : ℕ) (F f : ℕ → Prop) :=
  ∃k r,r<b^k ∧ f=corta (fun x=>F (b^k*x+r))

theorem grande (h : ¬Finito b f₀) (s : ℕ) :
    ∃R : Finset (ℕ → Prop),R.card=s ∧ ∀f∈R,Resto b f₀ f := by
  classical
  induction s with
  | zero => exact ⟨∅,by simp⟩
  | succ s ih =>
    obtain ⟨R,l,t⟩ := ih
    have u : ∃f,Resto b f₀ f ∧ f∉R := by
      by_contra! v
      apply h
      apply finito (s:=s)
      refine ⟨R,l.le,fun k r a=>?_⟩
      exact ⟨_,v _ ⟨k,r,a,rfl⟩,fun x p=>by simp [corta,p]⟩
    obtain ⟨f,a,c⟩ := u
    refine ⟨insert f R,by rw [card_insert_of_notMem c,l],?_⟩
    intro g q
    rcases mem_insert.mp q with rfl|r
    · exact a
    exact t _ r

theorem cero (h : Resto b f₀ g₀) : ¬g₀ 0 := by
  obtain ⟨_,_,_,rfl⟩ := h
  simp [corta]

end CodexBAvocetasColeccionesDeRestosDistintos
#print axioms CodexBAvocetasColeccionesDeRestosDistintos.grande
#print axioms CodexBAvocetasColeccionesDeRestosDistintos.cero
