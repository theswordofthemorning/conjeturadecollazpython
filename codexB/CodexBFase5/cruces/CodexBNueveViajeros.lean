import CodexBDosPesos

/- Codex B · Dos grupos de nueve con las mismas palabras durante
   dieciocho pasos. La separación entre bloques delata la rejilla. -/
namespace CodexBNueveViajeros
open CodexBAlineacion (llega U impares Brazo Par)
def letras (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, x => x%2+2*letras d j (U d x)
def test (p a b : ℕ) (i : Fin 3) : Bool :=
  let x := a+i.val
  let y := b+5*i.val
  decide (llega 1 18 x=146 ∧ llega 5 18 y=1 ∧
    impares 1 18 x=p ∧ impares 5 18 y=p ∧
    letras 1 18 x=letras 5 18 y)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
theorem nueve : ∀ i : Fin 3,
    test 3 1417516 9692 i=true ∧
    test 4 472497 3189 i=true ∧
    test 5 157489 1013 i=true := by
  decide +kernel

theorem destino : llega 1 74 146=1 ∧ llega 5 1 1=4 ∧ llega 5 2 1=2 ∧
    llega 5 3 1=1 := by decide +kernel

theorem desplazados : 9692%5=2 ∧ 3189%5=4 ∧ 1013%5=3 := by decide +kernel

theorem imposible (p a b j : ℕ) : ¬Par 5 j p a b 1 := by
  intro h
  have := CodexBAlineacion.consecutivos (by decide : Odd 5) h
  omega

end CodexBNueveViajeros
#print axioms CodexBNueveViajeros.nueve
#print axioms CodexBNueveViajeros.destino
#print axioms CodexBNueveViajeros.desplazados
#print axioms CodexBNueveViajeros.imposible
