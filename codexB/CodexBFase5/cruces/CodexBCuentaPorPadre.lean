import CodexBCortesPorPadre

/- Codex B · Clasificación exhaustiva de los 6800 padres según
   las dos profundidades de decisión en el parámetro t. -/
namespace CodexBCuentaPorPadre
open QuinceMenos CodexBCortesPorPadre CodexBArranque
variable {r b k : ℕ}

def grupo (b k : ℕ) := pendientes.filter (fun r=>decide (14*unidades r=b ∧ cifras r=k))

set_option maxRecDepth 60000
set_option maxHeartbeats 330000000
set_option Elab.async false

theorem directos : (grupo 0 23).length=4038 := by decide +kernel
theorem catorce : (grupo 14 23).length=4 := by decide +kernel
theorem veintiocho : (grupo 28 67).length=13 := by decide +kernel
theorem cuarenta : (grupo 42 23).length=120 := by decide +kernel
theorem noventa : (grupo 98 23).length=2625 := by decide +kernel

attribute [local irreducible] pendientes grupo Reinicios.peso Salidas.iterar
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem pertenece : r∈grupo b k ↔ Padre r ∧ 14*unidades r=b ∧ cifras r=k := by
  rw [grupo,List.mem_filter,decide_eq_true_eq,Padre]

theorem distintos (b k : ℕ) : (grupo b k).Nodup := by
  rw [grupo];exact CodexBPadresAltos.sin_repeticiones.filter _

theorem lista (p : Padre r) :
    r∈grupo 0 23 ∨ r∈grupo 14 23 ∨ r∈grupo 28 67 ∨ r∈grupo 42 23 ∨ r∈grupo 98 23 := by
  simp only [pertenece,p,true_and]
  unfold unidades cifras;split_ifs <;> omega

end CodexBCuentaPorPadre
#print axioms CodexBCuentaPorPadre.directos
#print axioms CodexBCuentaPorPadre.catorce
#print axioms CodexBCuentaPorPadre.veintiocho
#print axioms CodexBCuentaPorPadre.cuarenta
#print axioms CodexBCuentaPorPadre.noventa
#print axioms CodexBCuentaPorPadre.distintos
#print axioms CodexBCuentaPorPadre.lista
