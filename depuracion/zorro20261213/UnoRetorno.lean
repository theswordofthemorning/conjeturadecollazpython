/- El mismo sitio da una visita de un paso bajo el techo 2048/243. -/
import VisitaMargen
namespace Franjas.Margen
open Salidas Reinicios AlturaVecinas

theorem unPaso {n r M : Nat} (hn : 1<n) (hr : 0<r)
    (c : MarcoHasta n r M) (v : En n r Vecinos) (u : 243*M<2048*n+2878) :
    ∃ i m, 0<i ∧ i<r ∧ En n i Marca ∧ 0<m ∧ m<n ∧ 2048*m+2878≤243*M ∧
      3*m+1=2*iterar i n ∧ T m=iterar i n := by
  obtain ⟨i,d,a,b,h,_,_,g,e,_⟩ := visita hn hr c v (by omega)
  let t := iterar i n/27
  have f := h.2.2
  have l : iterar i n=27*t+20 := by unfold t; omega
  refine ⟨i,18*t+13,a,b,h,by omega,by omega,by omega,by omega,?_⟩
  unfold T
  split <;> omega

#print axioms unPaso
end Franjas.Margen
