import CodexBAvocetasSieteLeyesExactas

/- Codex B · R953 · Avocetas. Las entradas de las siete familias forman una partición binaria. Una fila que cumple las siete leyes es constante en cada flecha del mapa H. -/
namespace CodexBAvocetasUnMapaDeSieteRamas
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasLasSeisEntradasImpares (Siete todas)
open CodexBAvocetasSieteLeyesExactas (exactas)
open CodexBAvocetasUnaFilaConDosEscalas (h primera intervalo)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz llega_a_1_iff)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b n m r k t : ℕ} {f g : Fila}
theorem criterio : Collatz ↔ ∀ g, Siete g → ∀ x, 0<x → g x=g 1 := by
  constructor
  · intro c g s x p
    obtain ⟨f,u,rfl⟩ := (exactas g).mp s
    rw [primera u]
    exact u ((llega_a_1_iff (6*x-1)).mp (c _ (by omega)))
  intro s x p
  apply (clase x).mp
  apply intervalo (conserva 1) (n:=x) _ p (by omega)
  intro r v _
  exact (s _ (todas (conserva 1)) r v).trans (primera (conserva 1))

def H (x : ℕ) : ℕ :=
  if x%2=0 then 3*(x/2) else
  if x%4=3 then 3*x else
  if x%8=5 then (3*x+1)/8 else
  if x%16=1 then (3*x+1)/4 else
  if x%32=9 then (3*x+5)/32 else
  if x%64=25 then (3*x+5)/16 else (x+7)/64

theorem positiva (p : 0<x) : 0<H x := by
  unfold H
  split_ifs <;> omega

theorem fija : H 1=1 := by decide

theorem flecha (s : Siete g) (x : ℕ) : g x=g (H x) := by
  obtain ⟨a,b,c,d,e,f,t⟩ := s
  by_cases z : x=0
  · rw [z,show H 0=0 by decide]
  unfold H
  split_ifs
  · exact (congrArg g (show x=2*(x/2) by omega)).trans (a _ (by omega))
  · exact (congrArg g (show x=4*(x/4)+3 by omega)).trans
      ((t _).trans (congrArg g (by omega)))
  · exact (congrArg g (show x=8*(x/8)+5 by omega)).trans
      ((b _).trans (congrArg g (by omega)))
  · exact (congrArg g (show x=16*(x/16)+1 by omega)).trans
      ((d _).trans (congrArg g (by omega)))
  · exact (congrArg g (show x=32*(x/32)+9 by omega)).trans
      ((e _).trans (congrArg g (by omega)))
  · exact (congrArg g (show x=64*(x/64)+25 by omega)).trans
      ((f _).trans (congrArg g (by omega)))
  exact (congrArg g (show x=64*((x+7)/64)-7 by omega)).trans (c _ (by omega))

end CodexBAvocetasUnMapaDeSieteRamas
#print axioms CodexBAvocetasUnMapaDeSieteRamas.criterio
#print axioms CodexBAvocetasUnMapaDeSieteRamas.positiva
#print axioms CodexBAvocetasUnMapaDeSieteRamas.fija
#print axioms CodexBAvocetasUnMapaDeSieteRamas.flecha
