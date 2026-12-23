import CodexBVeredictoPorPadre

/- Codex B · El lector es válido en los 6800 padres. Se vuelve
   a contar la partición a partir de la lista inicial de W. -/
namespace CodexBCuentaDeImpares
open QuinceMenos (pendientes)
open CodexBVeredictoPorPadre (uno verifica decide_uno)
open CodexBDosPruebasParaTodos (basta)
open CodexBArranque (Padre)
set_option maxRecDepth 100000
set_option maxHeartbeats 420000000
set_option Elab.async false

theorem correctos : pendientes.all verifica=true := by decide +kernel
theorem uno_total : (pendientes.filter uno).length=6165 := by decide +kernel
theorem dos_total : (pendientes.filter (fun r=> !uno r)).length=635 := by decide +kernel

attribute [local irreducible] uno pendientes
variable {r : ℕ}

theorem lee (p : Padre r) : basta r 1 ↔ uno r=true :=
  decide_uno p (List.all_eq_true.mp correctos _ p)

theorem primera_clase (r : ℕ) : r∈pendientes.filter uno ↔ Padre r ∧ basta r 1 := by
  rw [List.mem_filter]
  exact ⟨fun a=>⟨a.1,(lee a.1).mpr a.2⟩,fun a=>⟨a.1,(lee a.1).mp a.2⟩⟩

theorem segunda_clase (r : ℕ) :
    r∈pendientes.filter (fun s=> !uno s) ↔ Padre r ∧ ¬basta r 1 := by
  rw [List.mem_filter,Bool.not_eq_true']
  exact ⟨fun a=>⟨a.1,by rw [lee a.1,a.2];decide⟩,fun a=>⟨a.1,
    Bool.eq_false_iff.mpr (fun t=>a.2 ((lee a.1).mpr t))⟩⟩

theorem cuenta :
    (pendientes.filter uno).toFinset.card=6165 ∧
    (pendientes.filter (fun r=> !uno r)).toFinset.card=635 :=
  ⟨(List.toFinset_card_of_nodup (CodexBPadresAltos.sin_repeticiones.filter _)).trans uno_total,
    (List.toFinset_card_of_nodup (CodexBPadresAltos.sin_repeticiones.filter _)).trans dos_total⟩

end CodexBCuentaDeImpares
#print axioms CodexBCuentaDeImpares.correctos
#print axioms CodexBCuentaDeImpares.primera_clase
#print axioms CodexBCuentaDeImpares.segunda_clase
#print axioms CodexBCuentaDeImpares.cuenta
