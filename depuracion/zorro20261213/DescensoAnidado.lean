/- Un valor físico suficientemente bajo da un elegido menor.
   La familia de muchas hojas ya desciende en la fecha cero. -/
import MarcasAnidadas
namespace DescensoAnidado
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal RedHuellas
open InduccionImpares IndiceTerminal
open MarcasAnidadas (Cadena c)
variable {n m l x s v L H j : Nat}

theorem porHoja (u : v/2<L) (p : Hojas H (InduccionImpares.origen v) s)
    (g : 2*s<3*v) : Menor v L H := by
  obtain ⟨i,h,q⟩ := p
  have a : 0<InduccionImpares.origen v := by unfold InduccionImpares.origen; split <;> omega
  have b := (cota (positivo a i) (Classical.choose_spec q.1)).1
  obtain ⟨k,t⟩ := IndiceTerminal.existe b q.2
  have r : k=0 ∨ Clases k := by
    by_cases e : s=1
    · have := t.2.2
      exact Or.inl (by omega)
    exact .inr ((dominio _).mp ⟨s,by omega,t⟩)
  have d : codigo k<v := by
    have := t.2.2
    unfold codigo; split <;> omega
  refine ⟨codigo k,d,(clasificacion _).mpr ⟨k,r,rfl⟩,?_⟩
  have lado : ∀ w, RaicesGrafo.Lado (w/2) (InduccionImpares.origen w) := by
    intro w; unfold RaicesGrafo.Lado InduccionImpares.origen; split <;> simp
  exact .unir (.hoja u (lado v) ⟨i,h,q⟩)
    (.vuelta (.hoja (show codigo k/2<L by omega) (lado _)
      ⟨0,Nat.zero_le _,by rw [InduccionImpares.valor]; exact IndiceTerminal.contiene t⟩))

theorem criterio (u : v/2<L) (h : PlazoHojas.Lista H (InduccionImpares.origen v) n)
    (g : 2*(16*n+11)<3*v) : Menor v L H := by
  obtain ⟨s,p⟩ := hay (a:=16*n+11) (by omega)
  have a : 0<InduccionImpares.origen v := by unfold InduccionImpares.origen; split <;> omega
  have b := RelojFuente.limite (by omega : 0<16*n+11) p.1
  exact porHoja u ((PlazoHojas.prefijo a p).mpr h) (by omega)

theorem familia (u : l<L) (e : c n=9*l+2) (p : Cadena n (j+1)) : Menor (2*l) L H := by
  cases p with
  | @paso n m j v _ =>
    obtain ⟨s,q⟩ := hay (a:=16*m+11) (by omega)
    have r := (MarcasAnidadas.tramos v).1
    have b := RelojFuente.limite (by omega : 0<16*m+11) q.1
    have w : InduccionImpares.origen (2*l)=c n := by
      unfold InduccionImpares.origen
      split <;> omega
    have z : Hoja (InduccionImpares.origen (2*l)) s := by
      rw [w]
      exact ⟨TerminalesHuella.unir r (TerminalesHuella.unir (uno (ramaR m)) q.1),q.2⟩
    unfold c at e
    exact porHoja (by omega) ⟨0,Nat.zero_le _,z⟩ (by omega)

end DescensoAnidado
#print axioms DescensoAnidado.criterio
#print axioms DescensoAnidado.familia
