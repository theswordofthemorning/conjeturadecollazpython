import CodexBDosTiemposObligados

/- Codex B · Ejemplo que obliga a 98 pasos de T en el
   reloj del candidato mayor. La certificación incluye todos
   los caminos posibles de esta red, sin un límite supuesto. -/
namespace CodexBPunta98
open CodexBExtremosDeRama CodexBDosTiemposObligados CodexBArranque
open CodexBRutaAbierta CodexBRedDeOmar Salidas
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option Elab.async false

def z : ℕ := 698791071815714564966061713669750811
def b : ℕ := 193889700428943207038289473433338367
def a : ℕ := 17932501548588491502059502744792831
def w0 : ℕ := 44780689738160927414989009750142623
def w1 : ℕ := 31027592012196724969869820352397471
def x : ℕ := 21498361720296071974122131385090207

local macro "verifica28" k:term : tactic =>
  `(tactic| (refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $k/4096,?_⟩,?_⟩ <;>
    (try unfold Padre) <;> decide +kernel))

theorem rama : Rama (max a x) x b 6 := by
  have h := base (max a x) (x:=x) (by rw [Inicio];decide +kernel)
  have h2 := amplia h (show C28 x w1 by verifica28 x)
    (by decide +kernel) (by decide +kernel)
  have h1 := amplia h2 (show C28 w1 w0 by verifica28 w1)
    (by decide +kernel) (by decide +kernel)
  have h0 := amplia h1 (show C28 w0 b by verifica28 w0)
    (by decide +kernel) (by decide +kernel)
  exact h0

theorem certificado : Horquilla a x z b 6 := by
  refine ⟨?_,?_,?_,?_,?_,?_,rama⟩
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (try unfold Padre) <;> decide +kernel
  · verifica28 a
  · rw [Inicio];decide +kernel
  · decide +kernel
  · rw [Final];decide +kernel
  · decide +kernel

theorem obligatorio :
    (¬Minima x) ∧ ∀ y w i j, y<x → Ruta x w i → Ruta y w j →
      y=a ∧ i=7 ∧ j=2 :=
  fuerza_largo certificado (by decide +kernel)

end CodexBPunta98
#print axioms CodexBPunta98.certificado
#print axioms CodexBPunta98.obligatorio
