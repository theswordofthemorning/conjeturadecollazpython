import CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor

/- Codex B · R1510 · Avocetas. En cualquier base y en ambos sentidos, un lector seguro cubre una fracción que se acerca a cero y ninguno reconoce exactamente a los ganadores sin plazo. -/
namespace CodexBAvocetasLasDosDireccionesDelLector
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

def Lee (b : ℕ) (F : ℕ → Prop) (s : ℕ) :=
  Bajas b F s ∨ Altas b F s

theorem catalogo (p : 0<b) (t : Lee b f₀ s) : Caben b f₀ (2^s) := by
  rcases t with l|l
  · obtain ⟨R,a,h⟩ := CodexBAvocetasLosRestosAlLeerDesdeLasUnidades.caben p l
    exact ⟨R,a.trans Nat.lt_two_pow_self.le,h⟩
  exact CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor.caben p l

theorem seguro (p : 1<b) (t : 0<d) (l : Lee b f₀ s) (h : ∀n,f₀ n → Solo d n) :
    ∃D>1,∃m,D=b^m ∧ ∀j,(valores f₀ (D^j)).card≤(D-1)^j :=
  acepta p t (finito (catalogo (by omega : 0<b) l)) h

theorem imposible (p : 1<b) (t : 0<d) (h : ∀n,0<n → (f₀ n ↔ Solo d n)) :
    ¬Lee b f₀ s :=
  fun l=>no_finito p t h (finito (catalogo (by omega : 0<b) l))

end CodexBAvocetasLasDosDireccionesDelLector
#print axioms CodexBAvocetasLasDosDireccionesDelLector.catalogo
#print axioms CodexBAvocetasLasDosDireccionesDelLector.seguro
#print axioms CodexBAvocetasLasDosDireccionesDelLector.imposible
