import CodexBCertificaMinimo
import CodexBUltimoTrito

/- Codex B · Testigo del trito 67. El veredicto se prueba
   en la red generada por las dos piezas, para este viajero. -/
namespace CodexBTritoQueda
open CodexBExtremosDeRama CodexBArranque CodexBCertificaMinimo
open CodexBRutaAbierta CodexBRedDeOmar Salidas
set_option maxRecDepth 60000
set_option maxHeartbeats 260000000
set_option Elab.async false

def z : ℕ := 450195648431661271596302419850786137338750339211068642459625706815515
def b : ℕ := 124913300884085052648373703988810650039087631587904090468229903647231
def a : ℕ := 11553001302222727466967855883264597708346242137525448459366959312639
def w3 : ℕ := 28849927348821394119616118090444622596181196643989780149103530159775
def w5 : ℕ := 19989503971349698010047349882309274327909392989680177430327785554079
def x : ℕ := 13850304168510476276822191887866922771968963762956795304315842068639

local macro "verifica28" k:term : tactic =>
  `(tactic| (refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $k/4096,?_⟩,?_⟩ <;>
    (try unfold Padre) <;> decide +kernel))

theorem caso : Minima a := by
  have h7 := CodexBCertificaMinimo.base a (x:=x) (CodexBUltimoTrito.aislado (by decide +kernel)
    (by decide +kernel) (by decide +kernel))
  have h5 := amplia h7 (show C28 x w5 by verifica28 x)
    (by decide +kernel) (by decide +kernel)
  have h3 := amplia h5 (show C28 w5 w3 by verifica28 w5)
    (by decide +kernel) (by decide +kernel)
  have h1 := amplia h3 (show C28 w3 b by verifica28 w3)
    (by decide +kernel) (by decide +kernel)
  have c : C14 b z := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (try unfold Padre) <;> decide +kernel
  have l : C28 a z := by verifica28 a
  exact doble (by rw [Final];decide +kernel) (by rw [Inicio];decide +kernel) l c (by decide +kernel) h1

theorem indice : Minima (P 93951 19587201101044934534654161043403791145064022721227770418577337) := caso

end CodexBTritoQueda
#print axioms CodexBTritoQueda.caso
#print axioms CodexBTritoQueda.indice
