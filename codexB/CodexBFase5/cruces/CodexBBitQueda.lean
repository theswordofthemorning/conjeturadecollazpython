import CodexBCertificaMinimo

/- Codex B · Testigo del bit 98. El veredicto se prueba
   en la red generada por las dos piezas, para este viajero. -/
namespace CodexBBitQueda
open CodexBExtremosDeRama CodexBArranque CodexBCertificaMinimo
open CodexBRutaAbierta CodexBRedDeOmar Salidas
set_option maxRecDepth 60000
set_option maxHeartbeats 260000000
set_option Elab.async false

def z : ℕ := 78145767245664790677558807902995880772616389203235762802799375188479
def w2 : ℕ := 18048515984277995605850234701325689756622476712328335895418004385439
def w4 : ℕ := 12505434678657257544327770490624168651889455325433853519832040472735
def x : ℕ := 8664750976667045600216216972236701804098056367572404946898197807263

local macro "verifica28" k:term : tactic =>
  `(tactic| (refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $k/4096,?_⟩,?_⟩ <;>
    (try unfold Padre) <;> decide +kernel))

theorem caso : Minima x := by
  have h6 := CodexBExtremosDeRama.base x (x:=x) (by rw [Inicio];decide +kernel)
  have h4 := amplia h6 (show C28 x w4 by verifica28 x)
    (by decide +kernel) (by decide +kernel)
  have h2 := amplia h4 (show C28 w4 w2 by verifica28 w4)
    (by decide +kernel) (by decide +kernel)
  have h0 := amplia h2 (show C28 w2 z by verifica28 w2)
    (by decide +kernel) (by decide +kernel)
  refine CodexBCertificaMinimo.simple ?_ h0
  apply fin_por_resto
  · rw [Padre];decide +kernel
  decide +kernel

theorem indice : Minima (P 159 14690400825783700900974217685676916849938382242113588031172346) := caso

end CodexBBitQueda
#print axioms CodexBBitQueda.caso
#print axioms CodexBBitQueda.indice
