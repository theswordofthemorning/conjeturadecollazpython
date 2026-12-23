import CodexBDosTiemposObligados

/- Codex B · Ejemplo que obliga a 126 pasos de T en el
   reloj del compañero menor. La certificación incluye todos
   los caminos posibles de esta red, sin un límite supuesto. -/
namespace CodexBPunta126
open CodexBExtremosDeRama CodexBDosTiemposObligados CodexBArranque
open CodexBRutaAbierta CodexBRedDeOmar Salidas
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000
set_option Elab.async false

def z : ℕ := 959038197815849362020663699350156353558806555
def b : ℕ := 266099033565595961783375739642550452957839871
def a : ℕ := 24611009872810288844060741182766553321598719
def w0 : ℕ := 61458129211419565984010239832105960923803295
def w1 : ℕ := 42583036799001953668588440189596495659008159
def w2 : ℕ := 29504884810067104576697828747573187251404959
def x : ℕ := 20443310132257451690030695908973253640192159

local macro "verifica28" k:term : tactic =>
  `(tactic| (refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $k/4096,?_⟩,?_⟩ <;>
    (try unfold Padre) <;> decide +kernel))

theorem rama : Rama (max a x) x b 8 := by
  have h := base (max a x) (x:=x) (by rw [Inicio];decide +kernel)
  have h3 := amplia h (show C28 x w2 by verifica28 x)
    (by decide +kernel) (by decide +kernel)
  have h2 := amplia h3 (show C28 w2 w1 by verifica28 w2)
    (by decide +kernel) (by decide +kernel)
  have h1 := amplia h2 (show C28 w1 w0 by verifica28 w1)
    (by decide +kernel) (by decide +kernel)
  have h0 := amplia h1 (show C28 w0 b by verifica28 w0)
    (by decide +kernel) (by decide +kernel)
  exact h0

theorem certificado : Horquilla a x z b 8 := by
  refine ⟨?_,?_,?_,?_,?_,?_,rama⟩
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (try unfold Padre) <;> decide +kernel
  · verifica28 a
  · rw [Inicio];decide +kernel
  · decide +kernel
  · rw [Final];decide +kernel
  · decide +kernel

theorem obligatorio :
    (¬Minima a) ∧ ∀ y w i j, y<a → Ruta a w i → Ruta y w j →
      y=x ∧ i=2 ∧ j=9 :=
  fuerza_corto certificado (by decide +kernel)

end CodexBPunta126
#print axioms CodexBPunta126.certificado
#print axioms CodexBPunta126.obligatorio
