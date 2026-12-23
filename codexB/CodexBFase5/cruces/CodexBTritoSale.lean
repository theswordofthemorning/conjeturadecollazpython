import CodexBCertificaMinimo

/- Codex B · Testigo del trito 67. El veredicto se prueba
   en la red generada por las dos piezas, para este viajero. -/
namespace CodexBTritoSale
open CodexBExtremosDeRama CodexBArranque CodexBCertificaMinimo
open CodexBRutaAbierta CodexBRedDeOmar Salidas
set_option maxRecDepth 60000
set_option maxHeartbeats 260000000
set_option Elab.async false

def z : ℕ := 502682188321601975249683852281172349151625150491
def b : ℕ := 139476451310964229072309780619057524572816245247
def a : ℕ := 12899920282470704720490459593798588079961960191
def w3 : ℕ := 32213426902606313997944778232707829157460258463
def w5 : ℕ := 22320001614379753380873693563779999861217820831
def w7 : ℕ := 15465056653926130520067490829576515625186623647
def x : ℕ := 44096339072968437746226668017131690716561407

local macro "verifica28" k:term : tactic =>
  `(tactic| (refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $k/4096,?_⟩,?_⟩ <;>
    (try unfold Padre) <;> decide +kernel))

theorem caso : ¬Minima a := by
  have r9 := quieta x
  have r7 := une r9 (ruta28 (show C28 x w7 by verifica28 x))
  have r5 := une r7 (ruta28 (show C28 w7 w5 by verifica28 w7))
  have r3 := une r5 (ruta28 (show C28 w5 w3 by verifica28 w5))
  have r1 := une r3 (ruta28 (show C28 w3 b by verifica28 w3))
  have c : C14 b z := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (try unfold Padre) <;> decide +kernel
  have l : C28 a z := by verifica28 a
  exact (CodexBCertificaMinimo.descarta l (une r1 (ruta14 c))).1 (by decide +kernel)

theorem indice : ¬Minima (P 93951 21870795834809544407298549387272454291385) := caso

end CodexBTritoSale
#print axioms CodexBTritoSale.caso
#print axioms CodexBTritoSale.indice
