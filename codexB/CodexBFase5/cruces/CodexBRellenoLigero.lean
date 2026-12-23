import CodexBBuscaDeRelevos

/- Codex B · Las hojas se validan en grupos de 103 raíces.
   La última igualdad comprueba que no queda ningún bit olvidado. -/
namespace CodexBRellenoLigero
open Lean Elab Tactic
open CodexBFranjasTernarias (uno liston)
open CodexBRondasDeRelevo (fila28)
open CodexBSemillaLigera (M)
open CodexBBuscaDeRelevos (lote extra0 prueba0)
set_option Elab.async false
set_option maxHeartbeats 400000000
set_option maxRecDepth 40000

def extra1 : ℕ := by run_tac closeMainGoal `extra1 (mkRawNatLit (lote 1))
theorem prueba1 : extra1=lote 1 := by decide +kernel

def extra2 : ℕ := by run_tac closeMainGoal `extra2 (mkRawNatLit (lote 2))
theorem prueba2 : extra2=lote 2 := by decide +kernel

def extra3 : ℕ := by run_tac closeMainGoal `extra3 (mkRawNatLit (lote 3))
theorem prueba3 : extra3=lote 3 := by decide +kernel

def extra4 : ℕ := by run_tac closeMainGoal `extra4 (mkRawNatLit (lote 4))
theorem prueba4 : extra4=lote 4 := by decide +kernel

def extra5 : ℕ := by run_tac closeMainGoal `extra5 (mkRawNatLit (lote 5))
theorem prueba5 : extra5=lote 5 := by decide +kernel

def extra6 : ℕ := by run_tac closeMainGoal `extra6 (mkRawNatLit (lote 6))
theorem prueba6 : extra6=lote 6 := by decide +kernel

def extra7 : ℕ := by run_tac closeMainGoal `extra7 (mkRawNatLit (lote 7))
theorem prueba7 : extra7=lote 7 := by decide +kernel

def extra8 : ℕ := by run_tac closeMainGoal `extra8 (mkRawNatLit (lote 8))
theorem prueba8 : extra8=lote 8 := by decide +kernel

def extra9 : ℕ := by run_tac closeMainGoal `extra9 (mkRawNatLit (lote 9))
theorem prueba9 : extra9=lote 9 := by decide +kernel

def extra10 : ℕ := by run_tac closeMainGoal `extra10 (mkRawNatLit (lote 10))
theorem prueba10 : extra10=lote 10 := by decide +kernel

def extra11 : ℕ := by run_tac closeMainGoal `extra11 (mkRawNatLit (lote 11))
theorem prueba11 : extra11=lote 11 := by decide +kernel

def extra12 : ℕ := by run_tac closeMainGoal `extra12 (mkRawNatLit (lote 12))
theorem prueba12 : extra12=lote 12 := by decide +kernel

def extra13 : ℕ := by run_tac closeMainGoal `extra13 (mkRawNatLit (lote 13))
theorem prueba13 : extra13=lote 13 := by decide +kernel

def extra14 : ℕ := by run_tac closeMainGoal `extra14 (mkRawNatLit (lote 14))
theorem prueba14 : extra14=lote 14 := by decide +kernel

def extra15 : ℕ := by run_tac closeMainGoal `extra15 (mkRawNatLit (lote 15))
theorem prueba15 : extra15=lote 15 := by decide +kernel

def extras := extra0 |||
  extra1 |||
  extra2 |||
  extra3 |||
  extra4 |||
  extra5 |||
  extra6 |||
  extra7 |||
  extra8 |||
  extra9 |||
  extra10 |||
  extra11 |||
  extra12 |||
  extra13 |||
  extra14 |||
  extra15

theorem todas : ((fila28 ||| extras ||| liston 1 3 24) &&& uno M)=uno M := by
  decide +kernel

end CodexBRellenoLigero
#print axioms CodexBRellenoLigero.prueba1
#print axioms CodexBRellenoLigero.prueba2
#print axioms CodexBRellenoLigero.prueba3
#print axioms CodexBRellenoLigero.prueba4
#print axioms CodexBRellenoLigero.prueba5
#print axioms CodexBRellenoLigero.prueba6
#print axioms CodexBRellenoLigero.prueba7
#print axioms CodexBRellenoLigero.prueba8
#print axioms CodexBRellenoLigero.prueba9
#print axioms CodexBRellenoLigero.prueba10
#print axioms CodexBRellenoLigero.prueba11
#print axioms CodexBRellenoLigero.prueba12
#print axioms CodexBRellenoLigero.prueba13
#print axioms CodexBRellenoLigero.prueba14
#print axioms CodexBRellenoLigero.prueba15
#print axioms CodexBRellenoLigero.todas
