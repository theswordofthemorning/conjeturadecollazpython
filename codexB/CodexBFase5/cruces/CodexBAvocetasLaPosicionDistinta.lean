import CodexBAvocetasDosParejasConTolerancia

/- Codex B · R967 · Avocetas. Entre tres posiciones de un mismo resto módulo B, un cambio de bit determina la única posición en desacuerdo con las otras dos. La escala c queda fuera del índice reducido. -/
namespace CodexBAvocetasLaPosicionDistinta
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBVentanaTernaria (largo periodo potencia)
open CodexBAvocetasElOrdenCompletoDelDos (divide_orden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b c d r i j k l m n B D w s : ℕ} {f g : Fila}
def Punto (B z : ℕ) := z<3*B ∧ z%3≠0

def Distinta (f : Fila) (c B z : ℕ) :=
  Punto B z ∧ ∀ y, Punto B y → y≡z [MOD B] → y≠z → h f (c*y)≠h f (c*z)

def Sale (f : Fila) (c B z : ℕ) :=
  ∃ y, Punto B y ∧ y≡z [MOD B] ∧ y%2=1 ∧ h f (c*y)≠h f (c*(y+3*B))

theorem tres (p : a<B) (l : y<3*B) (u : y≡a [MOD B]) :
    y=a ∨ y=a+B ∨ y=a+2*B := by
  have e : y%B=a := (show y%B=a%B from u).trans (Nat.mod_eq_of_lt p)
  have b := (Nat.div_lt_iff_lt_mul (by omega : 0<B)).mpr l
  have r := Nat.div_add_mod y B
  rw [e] at r
  interval_cases y/B <;> omega

theorem una (u : 3∣B) (p : a<B) (v : a%3≠0)
    (t : h f (c*a)≠h f (c*(a+B)) ∨ h f (c*(a+B))≠h f (c*(a+2*B))) :
    ∃ z, Distinta f c B z ∧ z≡a [MOD B] := by
  have l : a+B≡a [MOD B] := by unfold Nat.ModEq;rw [Nat.add_mod_right]
  have m : a+2*B≡a [MOD B] := by rw [mul_comm 2];exact Nat.add_mul_mod_self_left _ _ _
  by_cases b : h f (c*a)=h f (c*(a+B))
  · refine ⟨a+2*B,⟨⟨by omega,by omega⟩,?_⟩,m⟩
    intro y r e n
    rcases tres p r.1 (e.trans m) with rfl|rfl|rfl <;> grind
  by_cases d : h f (c*a)=h f (c*(a+2*B))
  · refine ⟨a+B,⟨⟨by omega,by omega⟩,?_⟩,l⟩
    intro y r e n
    rcases tres p r.1 (e.trans l) with rfl|rfl|rfl <;> grind
  refine ⟨a,⟨⟨by omega,v⟩,?_⟩,Nat.ModEq.refl _⟩
  intro y r e n
  rcases tres p r.1 e with rfl|rfl|rfl <;> grind

end CodexBAvocetasLaPosicionDistinta
#print axioms CodexBAvocetasLaPosicionDistinta.tres
#print axioms CodexBAvocetasLaPosicionDistinta.una
