import CodexBAvocetasElTamanoDeLosLectoresNoSeEstabiliza

/- Codex B · R1515 · Avocetas. Una matriz de respuestas con entrada b^k x+r exige tantos estados como filas distintas al leer desde arriba o columnas distintas al leer desde abajo. -/
namespace CodexBAvocetasLaMatrizDePrefijosYSufijos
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
open CodexBAvocetasLaLongitudQueExigeUnCatalogo (Acierta ventana cota)
open CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor (iguales)
open CodexBAvocetasLosRestosAlLeerDesdeLasUnidades (desde)

def Distintas (F : ℕ → Prop) (b k : ℕ) (X R : Finset ℕ) :=
  ∀x∈X,∀y∈X,(∀r∈R,F (b^k*x+r) ↔ F (b^k*y+r)) → x=y

def Diferentes (F : ℕ → Prop) (b k : ℕ) (X R : Finset ℕ) :=
  ∀r∈R,∀t∈R,(∀x∈X,F (b^k*x+r) ↔ F (b^k*x+t)) → r=t

variable {X R : Finset ℕ}

theorem altos (p : 0<b) (a : Altas b f₀ s) (u : ∀x∈X,0<x)
    (l : ∀r∈R,r<b^k) (v : Distintas f₀ b k X R) : X.card≤s := by
  classical
  obtain ⟨e,h⟩ := a
  have w : Set.InjOn e ↑X := by
    intro x c y z q
    apply v x c y z
    intro r g
    have tx := u _ c
    have ty := u _ z
    have d := iguales p (fun _ i _ j m=>(h _ i _ j m).2) tx ty q (l _ g)
    exact (h _ (by positivity) _ (by positivity) d).1
  rw [←card_image_of_injOn w]
  exact (card_le_univ _).trans (by simp)

theorem bajos (p : 0<b) (a : Bajas b f₀ s) (u : ∀x∈X,0<x)
    (l : ∀r∈R,r<b^k) (v : Diferentes f₀ b k X R) : R.card≤s := by
  classical
  obtain ⟨g,⟨i,h⟩,t⟩ := a
  have : Nonempty (Fin s) := ⟨i⟩
  have m : ∀r∈R,∃j,∀x>0,g i (b^k*x+r) ↔ g j x := fun _ z=>desde p t (l _ z) i
  choose! a w using m
  have j : Set.InjOn a ↑R := by
    intro r c q z d
    apply v r c q z
    intro x l'
    have tx := u _ l'
    have ha := w _ c _ tx
    rw [d] at ha
    exact ((h _ (by positivity)).trans ha).trans ((h _ (by positivity)).trans (w _ z _ tx)).symm
  rw [←card_image_of_injOn j]
  exact (card_le_univ _).trans (by simp)

end CodexBAvocetasLaMatrizDePrefijosYSufijos
#print axioms CodexBAvocetasLaMatrizDePrefijosYSufijos.altos
#print axioms CodexBAvocetasLaMatrizDePrefijosYSufijos.bajos
