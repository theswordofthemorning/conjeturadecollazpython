import CodexBAvocetasLosRestosAlLeerDesdeLasUnidades

/- Codex B · R1509 · Avocetas. Si el lector empieza por la cifra mayor, cada sufijo acepta un subconjunto del conjunto de estados alcanzados por prefijos positivos. -/
namespace CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor
open CodexBAvocetasElPrimerOrigenTrasElMayorCierre (Solo)
open CodexBAvocetasLosRestosDeUnLectorFinito (Finito)
open CodexBAvocetasLaCotaDelLectorConHuecos (valores acepta)
open CodexBAvocetasNingunNucleoFinito (no_finito)
open Finset
variable {a b d i j k m n p q r s t x y z B K L M N Q : ℕ}
variable {f₀ g₀ : ℕ → Prop} {R₀ S₀ : Finset (ℕ → Prop)}
open CodexBAvocetasLasConsultasConParteAltaPositiva (Caben finito no_caben corta)
open CodexBAvocetasLosRestosAlLeerDesdeLasUnidades (bloque)

def Altas (b : ℕ) (F : ℕ → Prop) (s : ℕ) :=
  ∃e : ℕ → Fin s,∀n>0,∀m>0,e n=e m →
    (F n ↔ F m) ∧ ∀r<b,e (b*n+r)=e (b*m+r)

theorem iguales (p : 0<b) {e : ℕ → Fin s}
    (h : ∀n>0,∀m>0,e n=e m → ∀r<b,e (b*n+r)=e (b*m+r))
    (u : 0<x) (v : 0<y) (w : e x=e y) (l : r<b^k) :
    e (b^k*x+r)=e (b^k*y+r) := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at l
    simpa [show r=0 by omega] using w
  | succ k ih =>
    obtain ⟨a,c,t⟩ := bloque p l
    rw [t x,t y]
    exact h _ (by positivity) _ (by positivity) (ih a) _ c

theorem caben (p : 0<b) (a : Altas b f₀ s) : Caben b f₀ (2^s) := by
  classical
  obtain ⟨e,h⟩ := a
  let lee : Finset (Fin s) → ℕ → Prop := fun S x=>e x∈S
  refine ⟨(univ : Finset (Fin s)).powerset.image lee,card_image_le.trans (by simp),?_⟩
  intro k r l
  let S := univ.filter fun i=>∃n>0,e n=i ∧ f₀ (b^k*n+r)
  refine ⟨lee S,mem_image.mpr ⟨S,mem_powerset.mpr (subset_univ _),rfl⟩,?_⟩
  intro x t
  constructor
  · intro v
    obtain ⟨_,n,u,c,w⟩ := mem_filter.mp v
    have g := iguales p (fun _ i _ j m=>(h _ i _ j m).2) u t c l
    exact (h _ (by positivity) _ (by positivity) g).1.mp w
  exact fun v=>mem_filter.mpr ⟨mem_univ _,x,t,rfl,v⟩

end CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor
#print axioms CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor.iguales
#print axioms CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor.caben
