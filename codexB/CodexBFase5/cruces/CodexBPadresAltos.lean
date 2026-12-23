import CodexBArranque
import PadresCompletos

/- Codex B · El primer tramo se verifica en los padres concretos.
   Todas las visitas posteriores al primer impar han de ser unidades
   módulo tres. La lista no contiene duplicados. -/
namespace CodexBPadresAltos
open CodexBArranque QuinceMenos
set_option maxRecDepth 42000
set_option maxHeartbeats 120000000
set_option Elab.async false

def unidades := pendientes.filter (fun r=>r%3 != 0)

theorem sin_repeticiones : pendientes.Nodup := Raices.distintos

theorem cuenta : unidades.length=2720 := by decide +kernel

theorem filtro {s : ℕ} : s∈unidades ↔ Padre s ∧ s%3≠0 := by
  simp only [unidades,Padre,List.mem_filter,bne_iff_ne]

def tramo (i : ℕ) := ((pendientes.drop i).take 400).all marca

theorem une {i : ℕ} (h : tramo i=true) (p : (pendientes.drop (i+400)).all marca=true) :
    (pendientes.drop i).all marca=true := by
  rw [←List.take_append_drop 400 (pendientes.drop i),List.all_append,List.drop_drop,
    p,Bool.and_true]
  exact h

private theorem c0 : tramo 0=true := by decide +kernel
private theorem c1 : tramo 400=true := by decide +kernel
private theorem c2 : tramo 800=true := by decide +kernel
private theorem c3 : tramo 1200=true := by decide +kernel
private theorem c4 : tramo 1600=true := by decide +kernel
private theorem c5 : tramo 2000=true := by decide +kernel
private theorem c6 : tramo 2400=true := by decide +kernel
private theorem c7 : tramo 2800=true := by decide +kernel
private theorem c8 : tramo 3200=true := by decide +kernel
private theorem c9 : tramo 3600=true := by decide +kernel
private theorem c10 : tramo 4000=true := by decide +kernel
private theorem c11 : tramo 4400=true := by decide +kernel
private theorem c12 : tramo 4800=true := by decide +kernel
private theorem c13 : tramo 5200=true := by decide +kernel
private theorem c14 : tramo 5600=true := by decide +kernel
private theorem c15 : tramo 6000=true := by decide +kernel
private theorem c16 : tramo 6400=true := by decide +kernel

theorem todos : pendientes.all marca=true := by
  change (pendientes.drop 0).all marca=true
  apply une c0
  apply une c1
  apply une c2
  apply une c3
  apply une c4
  apply une c5
  apply une c6
  apply une c7
  apply une c8
  apply une c9
  apply une c10
  apply une c11
  apply une c12
  apply une c13
  apply une c14
  apply une c15
  apply une c16
  rw [List.drop_eq_nil_of_le (by rw [QuinceMenos.cuenta])]
  rfl

attribute [local irreducible] pendientes unidades
theorem todas {r : ℕ} (g : Padre r) : marca r=true := List.all_eq_true.mp todos r g
theorem distintas : unidades.Nodup := by rw [unidades];exact sin_repeticiones.filter _

end CodexBPadresAltos
#print axioms CodexBPadresAltos.sin_repeticiones
#print axioms CodexBPadresAltos.cuenta
#print axioms CodexBPadresAltos.distintas
#print axioms CodexBPadresAltos.filtro
#print axioms CodexBPadresAltos.todas
