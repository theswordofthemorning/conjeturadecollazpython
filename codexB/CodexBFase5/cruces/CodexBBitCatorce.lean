import CodexBBitsDelCamino

/- Codex B · Testigos del bit catorce para los cuatro padres
   en los que el camino propio puede terminar en la primera pieza. -/
namespace CodexBBitCatorce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBRedDeOmar CodexBCortesPorPadre
open CodexBNudoCorto CodexBTextoDeUves CodexBDosExcepciones
open CodexBExtremosDeRama CodexBPeriodoPorPadre
variable {m r x y z : ℕ}

theorem cambia (p : Nudo r 3375 x z) (c : Cita m 3375 14 y z) (h : Inicio y) :
    ¬Periodo m (2^13*3^23) := by
  have l := (CodexBOrdenDeEntradas.orden p c).1
  apply testigo c.1 (CodexBOrdenDelCruce.excluye
      ((simple (.una _ _) _ _).mpr c) ((simple (.dos _ _) _ _).mpr p) l)
  exact CodexBCertificaMinimo.simple (CodexBCorteEn3375.corta c 23)
    (CodexBExtremosDeRama.base _ (CodexBTrasladoDeFilas.conserva h 13 23 (by decide)))

set_option maxRecDepth 60000
set_option maxHeartbeats 180000000
set_option Elab.async false

theorem tabla : QuinceMenos.pendientes.all (fun m=>decide (corto m →
    m=33279 ∨ m=229887 ∨ m=426495 ∨ m=492031))=true := by decide +kernel

local macro "comprueba" r:term "," x:term "," y:term "," z:term : tactic =>
  `(tactic| (
    apply cambia (r:=$r) (x:=$x) (y:=$y) (z:=$z)
    · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $x/4096,?_⟩,?_⟩ <;>
        (try unfold Padre) <;> decide +kernel
    · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (try unfold Padre) <;> decide +kernel
    rw [Inicio];decide +kernel))

theorem cuatro (p : Padre m) (q : corto m) : ¬Periodo m (2^13*3^23) := by
  have h := of_decide_eq_true (List.all_eq_true.mp tabla _ p) q
  rcases h with rfl|rfl|rfl|rfl
  · comprueba 1959, 22977981777831, 27604712849919, 99489177799983
  · comprueba 15519, 29084023274655, 104820708639231, 377780641140015
  · comprueba 21787, 117508162999579, 141169016865279, 508782304496943
  comprueba 7327, 37533118176415, 45090598453759, 162509445074223

end CodexBBitCatorce
#print axioms CodexBBitCatorce.cambia
#print axioms CodexBBitCatorce.tabla
#print axioms CodexBBitCatorce.cuatro
