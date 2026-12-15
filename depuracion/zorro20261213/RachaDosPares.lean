/- Criterio completo de F, C₁ y C₂ en el primer PP tras s≥2 impares.
   El único dato de visita necesario está en el corte 17. -/
import UnMenosLotes
import IzquierdoDosPares
import SinTernaPP
namespace RamaImpar.Dos
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2800000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem izquierdoFijo {n L q : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (x : iterar 16 n+1=2^(L+1)*q) :
    Listo n (17+L) (peso 16 n+2+L) (3^L*q-1) ↔
      Listo n 17 (peso 16 n+2) (iterar 16 n/2) :=
  desdeDiecisiete (List.all_eq_true.mp sinVecinos _ p) (by have := pesoPendiente p; omega) x

theorem rachaDosPares {n s q : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (n0 : 0<n) (l : 2≤s) (x : iterar 16 n+1=2^s*q) (u : iterar (16+s) n%4=0) :
    (Directa n (16+s+2) ↔ Listo n 17 (peso 16 n+2) (iterar 16 n/2)) ∧
    iterar (16+s+2) n%3=2 ∧
    ¬Listo n (16+s+2) (peso (16+s+2) n+3) (3*iterar (16+s+2) n+2) := by
  refine ⟨?_,sinTernaPP l (by have := pesoPendiente p; omega) x u⟩
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
  exact dosParesRacha p n0 (List.all_eq_true.mp sinVecinos _ p) (by omega) x u

#print axioms izquierdoFijo
#print axioms rachaDosPares
end RamaImpar.Dos
