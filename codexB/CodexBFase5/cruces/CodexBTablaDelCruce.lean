import CodexBFijaLasClaves

/- Codex B · Para distinguir las trece secuencias del lado
   opuesto a 33279 basta separar quince pares. Cada uno pide
   una marca de ocho tritos que ningún padre puede producir. -/
namespace CodexBMarcasDelCruce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCortesPorPadre CodexBCongruenciaDelCruce
open CodexBTablaDePatrones CodexBCambiaTresSiete CodexBPatronPropio
open CodexBSelloDeEntrada (sello ajuste)
open QuinceMenos
variable {r s t x y d b : ℕ}

def faltan : List ℕ :=
  [922,1084,1088,2750,3140,3433,3703,4004,4247,4405,4409,4675,4679,6056,6395]
def marca (r : ℕ) :=
  ((4*iterar 16 (CodexBPadresDelCruce.previo r)+19683-suma r)/coef r)%243
def salto (r s : ℕ) := if r%9=s%9 then 0 else if r%9=3 then 76 else 167
def posible (r s : ℕ) := (coef s*(marca r+salto r s)+suma s)%6561∉faltan
instance (r s : ℕ) : Decidable (posible r s) := by unfold posible;infer_instance
def marcaDoble (r s : ℕ) :=
    (opuesto r ∧ opuesto s ∧ Parecidas (r%9) (s%9) ∧ posible r s ∧ posible s r) → r=s
instance (r s : ℕ) : Decidable (marcaDoble r s) := by unfold marcaDoble Parecidas;infer_instance
set_option maxHeartbeats 260000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem tabla : pendientes.all (fun t=>!(CodexBCincoCopias.bits faltan).testBit (4*iterar 16 t%6561))=true :=
  by decide +kernel
theorem separacion : modelos.all (fun r=>modelos.all (fun s=>decide (marcaDoble r s)))=true :=
  by decide +kernel

end CodexBMarcasDelCruce
#print axioms CodexBMarcasDelCruce.tabla
#print axioms CodexBMarcasDelCruce.separacion

