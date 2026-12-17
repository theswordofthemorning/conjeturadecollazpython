/- Criterio de visita con una alternativa finita que se puede iterar. -/
import MarcaPendiente
namespace VisitaVeintisiete
open Salidas Copa TerminalesHuella InduccionImpares PesoVeintisiete

theorem desde26 {a : Nat} (u : a%27=26) : ∃ i, 0<i ∧ iterar i a%27=20 := by
  obtain ⟨_,⟨r,v,p,q,_⟩,_⟩ := VecinasPrefijo.existe a
  exact ⟨r+2,by omega,(MarcaPendiente.bloque u p q).2.2⟩

theorem visita {x : Nat} (g : x%3≠0) (b : ¬Llega x) :
    ∃ i, 0<i ∧ iterar i x%27=20 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%27=26
    · exact desde26 h
    by_cases d : ∃ i, 0<i ∧ i≤40 ∧ objetivo (iterar i x)
    · obtain ⟨i,j,_,p|p⟩ := d
      · exact ⟨i,j,p⟩
      obtain ⟨k,m,u⟩ := desde26 p
      exact ⟨i+k,by omega,by rw [sumar]; exact u⟩
    have a : ∀ i, 1<iterar i x := by
      intro i
      have := positivo (show 0<x by omega) i
      have r : iterar i x≠1 := fun u => b ⟨i,u⟩
      omega
    have e := general g h (a 0) (fun i u v => ⟨a i,fun f => d ⟨i,u,v,f⟩⟩)
    have s (i : Nat) : iterar i x%3≠0 := by
      induction i with
      | zero => exact g
      | succ i ih => rw [sumar i 1]; change T (iterar i x)%3≠0; unfold T; split <;> omega
    have t : ¬Llega (iterar 40 x) := by
      rintro ⟨i,k⟩
      exact b ⟨40+i,by rw [sumar]; exact k⟩
    obtain ⟨i,j,k⟩ := ih _ (by omega) (s 40) t
    exact ⟨40+i,by omega,by rw [sumar]; exact k⟩

theorem suficiente : (∀ x, 0<x → Llega x) ↔ ∀ y, y%27=20 → Llega y := by
  constructor
  · exact fun p y h => p y (by omega)
  intro p
  apply todos.mpr
  intro v _
  apply Classical.byContradiction
  intro b
  obtain ⟨i,_,a⟩ := visita (by unfold origen; split <;> omega) b
  obtain ⟨j,k⟩ := p _ a
  exact b ⟨i+j,by rw [sumar]; exact k⟩

end VisitaVeintisiete
#print axioms VisitaVeintisiete.desde26
#print axioms VisitaVeintisiete.visita
#print axioms VisitaVeintisiete.suficiente
