import RitmoPagos

/-!
  La ausencia de repetición fuerza la misma diferencia de fechas
  en todas las reuniones. En un ciclo basta volver por el tramo
  comprendido entre dos fechas iguales.
-/
namespace Desfase
open Finset CollatzLocal IgualdadIdentitaria Raices Lector
variable {a b c d e i j k m n r t x y z B D H K M N T : ℕ}
variable {P Q : ℕ → Prop}

def visto (x d : ℕ) : Prop := ∃ i j : ℕ, i < j ∧ j≤d ∧ collatz^[i] x=collatz^[j] x

theorem repite (hv : visto x d) : Futuro.repite x := by
  obtain ⟨i,j,h,_,he⟩ := hv
  exact ⟨i,j,h,he⟩

theorem inyectiva (h : ¬Futuro.repite x) : Function.Injective (fun i => collatz^[i] x) := by
  intro i j e
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (h ⟨i,j,ht,e⟩).elim
  · exact ht
  exact (h ⟨j,i,ht,e.symm⟩).elim

theorem diferencia (h : ¬Futuro.repite x)
    (hi : collatz^[i] y=collatz^[j] x) (ht : collatz^[t] y=collatz^[k] x) :
    i+k=t+j := by
  apply inyectiva h
  change collatz^[i+k] x=collatz^[t+j] x
  rw [Function.iterate_add_apply,Function.iterate_add_apply,←ht,←hi,
    ← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm i t]

theorem prolonga (hi : collatz^[i] y=collatz^[j] x) (hk : j≤k) :
    collatz^[i+(k-j)] y=collatz^[k] x := by
  rw [Nat.add_comm,Function.iterate_add_apply,hi,← Function.iterate_add_apply,Nat.sub_add_cancel hk]

theorem recorta (hv : visto x d) (hk : d≤k) (hj : j≤d) :
    ∃ s, j≤s ∧ s≤j+d ∧ collatz^[s] x=collatz^[k] x := by
  obtain ⟨a,b,ha,hb,he⟩ := hv
  suffices ht : ∀ n, max a j ≤ n → ∃ s, j ≤ s ∧ s ≤ j+d ∧ collatz^[s] x=collatz^[n] x
    from ht k (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n≤j+d
    · exact ⟨n,by omega,h,rfl⟩
    obtain ⟨s,h1,h2,hs⟩ := ih (n-b+a) (by omega) (by omega)
    refine ⟨s,h1,h2,hs.trans ?_⟩
    rw [Function.iterate_add_apply,he,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega : b≤n)]

theorem llega (hv : visto x d) (he : collatz^[i] y=collatz^[j] x) (hj : j≤d) (hk : d≤k) :
    ∃ t ≤ i+d, collatz^[t] y=collatz^[k] x := by
  obtain ⟨s,hs,ht,hv'⟩ := recorta hv hk hj
  exact ⟨i+(s-j),by omega,(prolonga he hs).trans hv'⟩

#print axioms inyectiva
#print axioms diferencia
#print axioms prolonga
#print axioms recorta
#print axioms llega
end Desfase
