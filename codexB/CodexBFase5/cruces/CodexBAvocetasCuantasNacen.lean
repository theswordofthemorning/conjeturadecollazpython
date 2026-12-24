import CodexBAvocetasConteoDeUnidades

/- Codex B · R691 · Avocetas. Cada nivel suficientemente alto añade exponencialmente muchas excepciones que no proceden de las dos reglas de copia. -/
namespace CodexBAvocetasCuantasNacen
open Finset
open CodexBAvocetasReflejo (retro)
open CodexBAvocetasLevantarElReflejo (Nivel)
open CodexBAvocetasReducirExcepciones (Nueva entra)
open CodexBAvocetasAjusteDeParidad (envia nueva distintas)
open CodexBAvocetasDosArboles (reflejo)
open CodexBAvocetasConteoDeUnidades (unidades pertenece dos_lados cifras)
open scoped Classical
attribute [local irreducible] CodexBAvocetasReflejo.retro

noncomputable def nacen (d : ℕ) := (range (2^d)).filter (Nueva d)

variable {y h d j : ℕ}

theorem criterio (d j : ℕ) : j∈nacen d ↔ Nueva d j := by
  rw [nacen,mem_filter,mem_range]
  exact ⟨And.right,fun t=>⟨entra t.1,t⟩⟩

theorem nivel (u : y∈unidades false h 2) : Nivel h y := by
  obtain ⟨f,a⟩ := (pertenece ..).mp u
  have t := (reflejo ..).mp f
  exact ⟨a,by rw [t];decide,by rw [(CodexBAvocetasLevantarElReflejo.partir ..).1,t];decide +kernel⟩

theorem inyeccion (h : ℕ) : (unidades false h 2).card≤(nacen (h+36)).card := by
  apply Finset.card_le_card_of_injOn (envia h)
  · exact fun _ u=>(criterio ..).mpr (nueva (nivel u))
  exact fun _ u _ v=>distintas (nivel u) (nivel v)

theorem exponencial (h : ℕ) :
    33^h*1784≤25^h*((nacen (h+36)).card*5000) := by
  have b := (dos_lados false h 2).1
  rw [cifras.1] at b
  exact b.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (inyeccion h)))

end CodexBAvocetasCuantasNacen
#print axioms CodexBAvocetasCuantasNacen.criterio
#print axioms CodexBAvocetasCuantasNacen.nivel
#print axioms CodexBAvocetasCuantasNacen.inyeccion
#print axioms CodexBAvocetasCuantasNacen.exponencial
