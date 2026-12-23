import CodexBSemillaLigera

/- Codex B · Alcance acumulado sobre 16 tritos. Cada fila propuesta
   por el evaluador va seguida de una prueba por reducción del núcleo. -/
namespace CodexBRondasDeRelevo
open Lean Elab Tactic
open CodexBFranjasTernarias (ronda)
open CodexBSemillaLigera (base K)
set_option Elab.async false
set_option maxHeartbeats 400000000
set_option maxRecDepth 30000

def avance (x : ℕ) := ronda 26 24 K x
def fila0 := base

def fila1 : ℕ := by run_tac closeMainGoal `fila1 (mkRawNatLit (avance fila0))
theorem paso1 : fila1=avance fila0 := by decide +kernel

def fila2 : ℕ := by run_tac closeMainGoal `fila2 (mkRawNatLit (avance fila1))
theorem paso2 : fila2=avance fila1 := by decide +kernel

def fila3 : ℕ := by run_tac closeMainGoal `fila3 (mkRawNatLit (avance fila2))
theorem paso3 : fila3=avance fila2 := by decide +kernel

def fila4 : ℕ := by run_tac closeMainGoal `fila4 (mkRawNatLit (avance fila3))
theorem paso4 : fila4=avance fila3 := by decide +kernel

def fila5 : ℕ := by run_tac closeMainGoal `fila5 (mkRawNatLit (avance fila4))
theorem paso5 : fila5=avance fila4 := by decide +kernel

def fila6 : ℕ := by run_tac closeMainGoal `fila6 (mkRawNatLit (avance fila5))
theorem paso6 : fila6=avance fila5 := by decide +kernel

def fila7 : ℕ := by run_tac closeMainGoal `fila7 (mkRawNatLit (avance fila6))
theorem paso7 : fila7=avance fila6 := by decide +kernel

def fila8 : ℕ := by run_tac closeMainGoal `fila8 (mkRawNatLit (avance fila7))
theorem paso8 : fila8=avance fila7 := by decide +kernel

def fila9 : ℕ := by run_tac closeMainGoal `fila9 (mkRawNatLit (avance fila8))
theorem paso9 : fila9=avance fila8 := by decide +kernel

def fila10 : ℕ := by run_tac closeMainGoal `fila10 (mkRawNatLit (avance fila9))
theorem paso10 : fila10=avance fila9 := by decide +kernel

def fila11 : ℕ := by run_tac closeMainGoal `fila11 (mkRawNatLit (avance fila10))
theorem paso11 : fila11=avance fila10 := by decide +kernel

def fila12 : ℕ := by run_tac closeMainGoal `fila12 (mkRawNatLit (avance fila11))
theorem paso12 : fila12=avance fila11 := by decide +kernel

def fila13 : ℕ := by run_tac closeMainGoal `fila13 (mkRawNatLit (avance fila12))
theorem paso13 : fila13=avance fila12 := by decide +kernel

def fila14 : ℕ := by run_tac closeMainGoal `fila14 (mkRawNatLit (avance fila13))
theorem paso14 : fila14=avance fila13 := by decide +kernel

def fila15 : ℕ := by run_tac closeMainGoal `fila15 (mkRawNatLit (avance fila14))
theorem paso15 : fila15=avance fila14 := by decide +kernel

def fila16 : ℕ := by run_tac closeMainGoal `fila16 (mkRawNatLit (avance fila15))
theorem paso16 : fila16=avance fila15 := by decide +kernel

def fila17 : ℕ := by run_tac closeMainGoal `fila17 (mkRawNatLit (avance fila16))
theorem paso17 : fila17=avance fila16 := by decide +kernel

def fila18 : ℕ := by run_tac closeMainGoal `fila18 (mkRawNatLit (avance fila17))
theorem paso18 : fila18=avance fila17 := by decide +kernel

def fila19 : ℕ := by run_tac closeMainGoal `fila19 (mkRawNatLit (avance fila18))
theorem paso19 : fila19=avance fila18 := by decide +kernel

def fila20 : ℕ := by run_tac closeMainGoal `fila20 (mkRawNatLit (avance fila19))
theorem paso20 : fila20=avance fila19 := by decide +kernel

def fila21 : ℕ := by run_tac closeMainGoal `fila21 (mkRawNatLit (avance fila20))
theorem paso21 : fila21=avance fila20 := by decide +kernel

def fila22 : ℕ := by run_tac closeMainGoal `fila22 (mkRawNatLit (avance fila21))
theorem paso22 : fila22=avance fila21 := by decide +kernel

def fila23 : ℕ := by run_tac closeMainGoal `fila23 (mkRawNatLit (avance fila22))
theorem paso23 : fila23=avance fila22 := by decide +kernel

def fila24 : ℕ := by run_tac closeMainGoal `fila24 (mkRawNatLit (avance fila23))
theorem paso24 : fila24=avance fila23 := by decide +kernel

def fila25 : ℕ := by run_tac closeMainGoal `fila25 (mkRawNatLit (avance fila24))
theorem paso25 : fila25=avance fila24 := by decide +kernel

def fila26 : ℕ := by run_tac closeMainGoal `fila26 (mkRawNatLit (avance fila25))
theorem paso26 : fila26=avance fila25 := by decide +kernel

def fila27 : ℕ := by run_tac closeMainGoal `fila27 (mkRawNatLit (avance fila26))
theorem paso27 : fila27=avance fila26 := by decide +kernel

def fila28 : ℕ := by run_tac closeMainGoal `fila28 (mkRawNatLit (avance fila27))
theorem paso28 : fila28=avance fila27 := by decide +kernel

def fila : ℕ → ℕ
| 0 => fila0
| 1 => fila1
| 2 => fila2
| 3 => fila3
| 4 => fila4
| 5 => fila5
| 6 => fila6
| 7 => fila7
| 8 => fila8
| 9 => fila9
| 10 => fila10
| 11 => fila11
| 12 => fila12
| 13 => fila13
| 14 => fila14
| 15 => fila15
| 16 => fila16
| 17 => fila17
| 18 => fila18
| 19 => fila19
| 20 => fila20
| 21 => fila21
| 22 => fila22
| 23 => fila23
| 24 => fila24
| 25 => fila25
| 26 => fila26
| 27 => fila27
| 28 => fila28
| _ => 0

end CodexBRondasDeRelevo
#print axioms CodexBRondasDeRelevo.paso1
#print axioms CodexBRondasDeRelevo.paso2
#print axioms CodexBRondasDeRelevo.paso3
#print axioms CodexBRondasDeRelevo.paso4
#print axioms CodexBRondasDeRelevo.paso5
#print axioms CodexBRondasDeRelevo.paso6
#print axioms CodexBRondasDeRelevo.paso7
#print axioms CodexBRondasDeRelevo.paso8
#print axioms CodexBRondasDeRelevo.paso9
#print axioms CodexBRondasDeRelevo.paso10
#print axioms CodexBRondasDeRelevo.paso11
#print axioms CodexBRondasDeRelevo.paso12
#print axioms CodexBRondasDeRelevo.paso13
#print axioms CodexBRondasDeRelevo.paso14
#print axioms CodexBRondasDeRelevo.paso15
#print axioms CodexBRondasDeRelevo.paso16
#print axioms CodexBRondasDeRelevo.paso17
#print axioms CodexBRondasDeRelevo.paso18
#print axioms CodexBRondasDeRelevo.paso19
#print axioms CodexBRondasDeRelevo.paso20
#print axioms CodexBRondasDeRelevo.paso21
#print axioms CodexBRondasDeRelevo.paso22
#print axioms CodexBRondasDeRelevo.paso23
#print axioms CodexBRondasDeRelevo.paso24
#print axioms CodexBRondasDeRelevo.paso25
#print axioms CodexBRondasDeRelevo.paso26
#print axioms CodexBRondasDeRelevo.paso27
#print axioms CodexBRondasDeRelevo.paso28
