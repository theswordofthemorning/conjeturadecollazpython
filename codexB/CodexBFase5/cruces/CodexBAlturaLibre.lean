import CodexBSubidasDesdeVeinte

/- Codex B · R213. Se puede duplicar la altura relativa sin
   perder la libertad de elegir la terminación binaria. -/
namespace CodexBAlturaLibre
open CodexBAntesDeDosImpares (sigue toma indice)
open CodexBVallesYAltos (Valle Alto Sube)
open CodexBCancelaLaSubida (normal representante)
open CodexBInicioDeUnaSubida (Entra)
open CodexBDocePuentes (Puente)
open CodexBCincoEntradasAValles (levanta)
open CodexBSubidasDesdeVeinte (Abierto Libre)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b r s t u v k m n H B K : ℕ}
set_option maxHeartbeats 1800000

def ConTres (a H B K : ℕ) :=
  ∃ x t, ∀ j, let z := x+3^t*j; z%3=0 ∧ B<normal z ∧ normal z≡a [MOD 72*3^H] ∧ 2^K*normal z≤z

theorem duplica (h : Libre a H B K) : ConTres a H B (K+1) := by
  obtain ⟨x,t,g⟩ := h
  obtain ⟨m,_,p⟩ := CodexBDosOrdenesUnPeso.fija (by decide : 0<4)
    ((show Nat.Coprime 3 4 by decide).pow_left t) x 0
  rw [add_comm,Nat.modEq_zero_iff_dvd] at p
  obtain ⟨w,e⟩ := p
  refine ⟨9*w,2+t,fun j=>?_⟩
  let y := w+3^t*j
  have u : x+3^t*(m+4*j)=4*y := by
    unfold y;rw [mul_add,←add_assoc,e];ring
  have v : 9*w+3^(2+t)*j=9*y := by unfold y;rw [pow_add];ring
  have k := g (m+4*j)
  dsimp only at k ⊢
  rw [u] at k
  have l := (representante (4*y)).1
  have r : normal (9*y)=normal (4*y) := levanta 2 y (by omega)
  rw [v,r,pow_succ']
  exact ⟨by omega,k.1,k.2.1,by rw [mul_assoc];omega⟩

theorem todos (p : Abierto a) (H B K : ℕ) : ConTres a H B (K+1) := by
  apply duplica
  induction K with
  | zero => exact CodexBSubidasDesdeVeinte.base p H B
  | succ K ih =>
    obtain ⟨x,t,g⟩ := duplica ih
    exact ⟨x,t,fun j=>(g j).2⟩

theorem cumbre (t : ℕ) : sigue (32*t+27)=27*t+23 := by
  rw [show 32*t+27=8*(4*t+3)+3 by omega,CodexBCuatroFormulasParaTodos.tres,
      CodexBAntesDeDosImpares.propia (by omega),indice]
  omega

theorem suelta (e : k%3=0) (g : k%32=27) (u : Valle (sigue k)) :
    Puente (normal k) (sigue k) ∧ 32*sigue k=27*k+7 := by
  have a : Alto k := ⟨.inl e,by unfold Sube;omega⟩
  refine ⟨⟨k,a,rfl,CodexBCancelaLaSubida.fija u⟩,?_⟩
  obtain ⟨t,rfl⟩ := (show ∃ t, k=32*t+27 from ⟨k/32,by omega⟩)
  rw [cumbre]
  omega

end CodexBAlturaLibre
#print axioms CodexBAlturaLibre.duplica
#print axioms CodexBAlturaLibre.todos
#print axioms CodexBAlturaLibre.cumbre
#print axioms CodexBAlturaLibre.suelta
