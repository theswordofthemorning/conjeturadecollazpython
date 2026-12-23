import CodexBVallesYAltos

/- Codex B · R205. Se cancela una subida hacia atrás o una
   bajada hacia delante. Cada sustitución disminuye el entero
   y conserva el destino. Las únicas flechas que pueden cambiar
   de representante nacen en los altos. -/
namespace CodexBCancelaLaSubida
open CodexBAntesDeDosImpares (sigue valor)
open CodexBInicioDeUnaSubida (Entra)
open CodexBVallesYAltos
open CodexBIdentidadEnCuatroFilas (imagen)
open IgualdadIdentitaria (Identicos identicos_trans identicos_refl identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {r s t : ℕ}
set_option maxHeartbeats 1600000

def normal (r : ℕ) : ℕ :=
  if _e : r=0 then 0
  else if _a : Entra r then normal (previo r)
  else if _h : Sube r then r
  else normal (sigue r)
termination_by r
decreasing_by
  · exact (anterior (by omega) _a).2.1
  exact (desciende (by omega) _h).1

theorem cero : normal 0=0 := by rw [normal,dite_eq_left rfl]

theorem fija (h : Valle r) : normal r=r := by
  rw [normal,dite_eq_right (minimo h).ne',dite_eq_right h.1,dite_eq_left h.2]

theorem cancela (p : 0<r) (g : Entra r) : normal r=normal (previo r) := by
  rw [normal,dite_eq_right p.ne',dite_eq_left g]

theorem baja (p : 0<r) (g : ¬Entra r) (h : ¬Sube r) : normal r=normal (sigue r) := by
  rw [normal,dite_eq_right p.ne',dite_eq_right g,dite_eq_right h]

theorem representante (r : ℕ) :
    normal r≤r ∧ (normal r=0 ∨ Valle (normal r)) ∧ Identicos (valor r) (valor (normal r)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases Nat.eq_zero_or_pos r with e|p
    · subst r;rw [cero];exact ⟨le_rfl,.inl rfl,identicos_refl _⟩
    by_cases g : Entra r
    · obtain ⟨_,l,_,u⟩ := anterior p g
      obtain ⟨w,t,a⟩ := ih _ l
      have b := imagen (previo r)
      rw [u] at b
      rw [cancela p g]
      exact ⟨w.trans l.le,t,identicos_trans (identicos_symm b) a⟩
    by_cases h : Sube r
    · have u : Valle r := ⟨g,h⟩
      rw [fija u]
      exact ⟨le_rfl,.inr u,identicos_refl _⟩
    have l := (desciende p h).1
    obtain ⟨w,t,a⟩ := ih _ l
    rw [baja p g h]
    exact ⟨w.trans l.le,t,identicos_trans (imagen r) a⟩

theorem idempotente (r : ℕ) : normal (normal r)=normal r := by
  rcases (representante r).2.1 with e|h
  · rw [e,cero]
  exact fija h

theorem subiendo (p : 0<r) (h : Sube r) : normal r=normal (sigue r) := by
  obtain ⟨u,t⟩ := revierte p h
  have v := (CodexBCuatroFormulasParaTodos.donde p).mpr h
  rw [cancela (p.trans v) u,t]

theorem salvo_altos (h : ¬Alto r) : normal r=normal (sigue r) := by
  rcases Nat.eq_zero_or_pos r with e|p
  · rw [e,CodexBCuatroFormulasParaTodos.cero]
  by_cases g : Sube r
  · exact subiendo p g
  exact baja p (fun t=>h ⟨t,g⟩) g

theorem positivo (p : 0<r) (g : Entra r ∨ Sube r) : Valle (normal r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases a : Entra r
    · obtain ⟨q,l,k,_⟩ := anterior p a
      rw [cancela p a]
      exact ih _ l q (.inr k)
    have v : Valle r := ⟨a,g.resolve_left a⟩
    rw [fija v];exact v

end CodexBCancelaLaSubida
#print axioms CodexBCancelaLaSubida.fija
#print axioms CodexBCancelaLaSubida.representante
#print axioms CodexBCancelaLaSubida.idempotente
#print axioms CodexBCancelaLaSubida.salvo_altos
#print axioms CodexBCancelaLaSubida.positivo
