import CodexBCuentaDeImpares

/- Codex B · Se añade a las 39 plantillas un dato fijo por padre,
   la suficiencia de un impar adicional en la red de 44. -/
namespace CodexBTablaCuarentaYTres
open QuinceMenos (pendientes)
open CodexBTablaDePatrones (modelo modelos)
open CodexBVeredictoPorPadre (uno)
open CodexBArranque (Padre)
set_option maxRecDepth 90000
set_option maxHeartbeats 440000000
set_option Elab.async false

def lista := modelos ++ [6471,1819,871,7935]
def firma (r : ℕ) := (modelo r,uno r)
def claves := lista.map firma

theorem cuenta : lista.length=43 ∧ claves.Nodup := by decide +kernel
theorem bien : lista.all (fun r=>pendientes.contains r && decide (Reinicios.peso 16 r≤14))=true :=
  by decide +kernel
theorem total : pendientes.all (fun r=>claves.contains (firma r))=true :=
  by decide +kernel

attribute [local irreducible] pendientes lista firma
variable {r s : ℕ}

theorem datos (a : r∈lista) : Padre r ∧ Reinicios.peso 16 r≤14 := by
  have h := List.all_eq_true.mp bien r a
  rwa [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h

theorem unica (a : r∈lista) (b : s∈lista) (e : firma r=firma s) : r=s := by
  have t : (lista.map firma).Nodup := cuenta.2
  exact List.inj_on_of_nodup_map t a b e

theorem cubre (p : Padre r) : ∃ s∈lista, firma s=firma r := by
  have h := List.all_eq_true.mp total r p
  exact List.mem_map.mp (List.contains_iff_mem.mp h)

end CodexBTablaCuarentaYTres
#print axioms CodexBTablaCuarentaYTres.cuenta
#print axioms CodexBTablaCuarentaYTres.bien
#print axioms CodexBTablaCuarentaYTres.total
#print axioms CodexBTablaCuarentaYTres.unica
#print axioms CodexBTablaCuarentaYTres.cubre
