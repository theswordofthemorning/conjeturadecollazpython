/- Un plazo que absorbe todas las hojas caracteriza la repetición.
   En el otro caso hay encuentros ordinarios posteriores al plazo
   en un mismo valor 20 módulo 27 para la componente entera. -/
import DosRepresentantes
namespace SincroniaHuellas
open Salidas TerminalesHuella RedHuellas OrdenHuellas RaicesGrafo
open ComponenteTerminal ParesRelativos
variable {L H x y n t : Nat}

def Cerrada (L H x : Nat) := ∀ i, Dentro L H x (iterar i x)

theorem inicial (p : Admite L x) (H : Nat) : Miembro L H x x := by
  obtain ⟨t,h⟩ := hay (admitePos p)
  have q : Red L H x t := RedHuellas.inicio p.choose_spec.1 p.choose_spec.2
    (Nat.zero_le H) _ h
  exact ⟨p,q.unir q.vuelta⟩

theorem cerrada (p : Admite L x) : Repite x ↔ ∃ H, Cerrada L H x := by
  constructor
  · rintro ⟨a,b,h,r⟩
    refine ⟨b,?_⟩
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases q : i≤b
      · exact RedHuellas.inicio p.choose_spec.1 p.choose_spec.2 q
      have z : iterar i x=iterar (a+(i-b)) x := by
        conv => lhs; rw [show i=b+(i-b) by omega,sumar,← r]
        rw [sumar]
      rw [z]
      exact ih _ (by omega)
  rintro ⟨H,h⟩
  apply Classical.byContradiction
  intro g
  obtain ⟨i,t,q,w⟩ := nueva (inicial p H) g
  exact w (h _ _ q)

theorem misma (p : Admite L x) (h : Cerrada L H x) (a : Miembro L H x y) :
    Cerrada L H y := by
  intro i t u
  rcases ProlongacionTotal.iteraciones p a.1 a.2 i t u with v|⟨j,v⟩
  · exact a.2.vuelta.unir v
  exact a.2.vuelta.unir (h j t ⟨v,u.2⟩)

theorem encuentro (p : Admite L x) (H : Nat) (g : ¬Repite x) :
    ∃ n, ∀ y, Miembro L H x y → ∃ k, H<k ∧ iterar k y=27*n+20 := by
  obtain ⟨i,t,u,v⟩ := nueva (inicial p H) g
  obtain ⟨n,h⟩ := comun (inicial p H) u v
  refine ⟨n,?_⟩
  intro y a
  obtain ⟨m,d,u,c,_,_,w⟩ := h y a
  exact ⟨_,by omega,w⟩

theorem grande (p : Admite L x) (g : ¬Repite x) (M : Nat) :
    ∃ H, M≤H ∧ ∃ n, M<n ∧ ∀ y, Miembro L H x y →
      ∃ k, H<k ∧ iterar k y=27*n+20 := by
  obtain ⟨i,h⟩ := permanencia g (27*M+20)
  obtain ⟨n,u⟩ := encuentro p (M+i) g
  obtain ⟨k,v,w⟩ := u _ (inicial p (M+i))
  have q := h k _ (by omega) (mismo _)
  exact ⟨M+i,by omega,n,by omega,u⟩

end SincroniaHuellas
#print axioms SincroniaHuellas.cerrada
#print axioms SincroniaHuellas.misma
#print axioms SincroniaHuellas.grande
