import CodexBPuestoLigero
import CodexBMapaDeBits

/- Codex B · Para cada peso se guarda la posición exacta de la
   salida en la fecha 16. Dos mapas bastan para los pesos 11 y 12.
   El cálculo de las constantes separa las comprobaciones del núcleo. -/
namespace CodexBSemillaLigera
open Salidas (iterar)
open Reinicios (peso)
open QuinceMenos (pendientes)
open CodexBMapaDeBits
open Lean Elab Tactic
set_option maxRecDepth 70000
set_option maxHeartbeats 300000000
set_option Elab.async false

def M : ℕ := 43046721
def K : ℕ := 14348907
def tabla : ℕ := by run_tac closeMainGoal `tabla (mkRawNatLit (cubreLista pendientes))
theorem tabla_ok : tabla=cubreLista pendientes := by decide +kernel

def origenes (p : ℕ) : Mapa ℕ :=
  mapa 0 (iterar 16) (pendientes.filter (fun r=>peso 16 r==p))

def arbol11 : Mapa ℕ := by run_tac closeMainGoal `arbol11 (toExpr (origenes 11))
def arbol12 : Mapa ℕ := by run_tac closeMainGoal `arbol12 (toExpr (origenes 12))

def ofrece (p r : ℕ) : Option ℕ :=
  if tabla.testBit r && peso 16 r==p then some (iterar 16 r) else none

def s11 : ℕ := by run_tac closeMainGoal `s11 (mkRawNatLit (pinta (ofrece 11) 0 arbol11))
def s12 : ℕ := by run_tac closeMainGoal `s12 (mkRawNatLit (pinta (ofrece 12) 0 arbol12))
theorem once_ok : s11=pinta (ofrece 11) 0 arbol11 := by decide +kernel
theorem doce_ok : s12=pinta (ofrece 12) 0 arbol12 := by decide +kernel

def copia (n x : ℕ) : ℕ := x ||| (x <<< n) ||| (x <<< (2*n))

def inicial : ℕ := copia (3^15) (copia (3^14) (copia (3^13) s11 ||| s12))
def base : ℕ := by run_tac closeMainGoal `base (mkRawNatLit inicial)
theorem base_ok : base=inicial := by decide +kernel

end CodexBSemillaLigera
#print axioms CodexBSemillaLigera.tabla_ok
#print axioms CodexBSemillaLigera.once_ok
#print axioms CodexBSemillaLigera.doce_ok
#print axioms CodexBSemillaLigera.base_ok
