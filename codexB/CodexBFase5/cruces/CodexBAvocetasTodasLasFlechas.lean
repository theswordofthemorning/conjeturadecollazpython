import CodexBAvocetasUnMapaDeSieteRamas

/- Codex B · R954 · Avocetas. Resuelta cada rama sin ambigüedad, se obtiene la equivalencia entre las siete leyes y la invariancia bajo H. -/
namespace CodexBAvocetasTodasLasFlechas
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasLasSeisEntradasImpares (Siete todas)
open CodexBAvocetasSieteLeyesExactas (exactas)
open CodexBAvocetasUnaFilaConDosEscalas (h primera intervalo)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz llega_a_1_iff)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b n m r k t : ℕ} {f g : Fila}
open CodexBAvocetasUnMapaDeSieteRamas (H fija positiva flecha criterio)
theorem rama0 (k : ℕ) : H (2*k)=3*k := by
  unfold H
  split_ifs <;> omega

theorem rama1 (k : ℕ) : H (4*k+3)=12*k+9 := by
  unfold H
  split_ifs <;> omega

theorem rama2 (k : ℕ) : H (8*k+5)=3*k+2 := by
  unfold H
  split_ifs <;> omega

theorem rama3 (k : ℕ) : H (16*k+1)=12*k+1 := by
  unfold H
  split_ifs <;> omega

theorem rama4 (k : ℕ) : H (32*k+9)=3*k+1 := by
  unfold H
  split_ifs <;> omega

theorem rama5 (k : ℕ) : H (64*k+25)=12*k+5 := by
  unfold H
  split_ifs <;> omega

theorem rama6 (k : ℕ) : H (64*k+57)=k+1 := by
  unfold H
  split_ifs <;> omega

theorem rama7 (p : 0<k) : H (64*k-7)=k := by
  unfold H
  split_ifs <;> omega

theorem siete (g : Fila) : Siete g ↔ ∀ x, g x=g (H x) := by
  refine ⟨flecha,fun s=>?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro k _
    simpa only [rama0] using s (2*k)
  · intro k
    simpa only [rama2] using s (8*k+5)
  · intro k p
    simpa only [rama7 p] using s (64*k-7)
  · intro k
    simpa only [rama3] using s (16*k+1)
  · intro k
    simpa only [rama4] using s (32*k+9)
  · intro k
    simpa only [rama5] using s (64*k+25)
  intro k
  simpa only [rama1] using s (4*k+3)

end CodexBAvocetasTodasLasFlechas
#print axioms CodexBAvocetasTodasLasFlechas.rama0
#print axioms CodexBAvocetasTodasLasFlechas.rama1
#print axioms CodexBAvocetasTodasLasFlechas.rama2
#print axioms CodexBAvocetasTodasLasFlechas.rama3
#print axioms CodexBAvocetasTodasLasFlechas.rama4
#print axioms CodexBAvocetasTodasLasFlechas.rama5
#print axioms CodexBAvocetasTodasLasFlechas.rama6
#print axioms CodexBAvocetasTodasLasFlechas.rama7
#print axioms CodexBAvocetasTodasLasFlechas.siete
