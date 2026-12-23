import CodexBCertificaMinimo

/- Codex B · Testigo del bit 98. El veredicto se prueba
   en la red generada por las dos piezas, para este viajero. -/
namespace CodexBBitSale
open CodexBExtremosDeRama CodexBArranque CodexBCertificaMinimo
open CodexBRutaAbierta CodexBRedDeOmar Salidas
set_option maxRecDepth 60000
set_option maxHeartbeats 260000000
set_option Elab.async false

def z : ℕ := 3463387262886028066863482329413455151
def b : ℕ := 960966941271227012269323688548663807
def a : ℕ := 88878063787632775994064812348960511
def w3 : ℕ := 221944550692969882927413181759696543
def w5 : ℕ := 153780681103787689757127874427093151
def x : ℕ := 106551378742609123667543432949792927

local macro "verifica28" k:term : tactic =>
  `(tactic| (refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $k/4096,?_⟩,?_⟩ <;>
    (try unfold Padre) <;> decide +kernel))

theorem caso : ¬Minima x := by
  have r7 := quieta x
  have r5 := une r7 (ruta28 (show C28 x w5 by verifica28 x))
  have r3 := une r5 (ruta28 (show C28 w5 w3 by verifica28 w5))
  have r1 := une r3 (ruta28 (show C28 w3 b by verifica28 w3))
  have c : C14 b z := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (try unfold Padre) <;> decide +kernel
  have l : C28 a z := by verifica28 a
  exact (CodexBCertificaMinimo.descarta l (une r1 (ruta14 c))).2 (by decide +kernel)

theorem indice : ¬Minima (P 159 180649445839113233214557957882) := caso

end CodexBBitSale
#print axioms CodexBBitSale.caso
#print axioms CodexBBitSale.indice
