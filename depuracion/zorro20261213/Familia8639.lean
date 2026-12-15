/- La misma fórmula de menor para las cinco progresiones de 8639.
   Los dos plazos útiles corresponden a cifras distintas del origen. -/
import VisitanteDesplazado
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2000000
attribute [local irreducible] iterar peso T

def origen8639 (t : Nat) := 8639+65536*t
def menor8639 (t : Nat) := 8191+62208*t

theorem visita8639 (t : Nat) :
    0<menor8639 t ∧ menor8639 t<origen8639 t ∧
      iterar 16 (origen8639 t)=210194+1594323*t ∧
      iterar 8 (menor8639 t)+243=iterar 16 (origen8639 t) := by
  unfold origen8639 menor8639
  have o : iterar 16 8639=210194 ∧ peso 16 8639=13 ∧
      iterar 8 8191=209951 ∧ peso 8 8191=8 := by decide +kernel
  rw [show 65536=2^16 by decide, show 62208*t=2^8*(243*t) by omega,
      (alzar 16 8639 _).1,(alzar 8 8191 _).1,o.1,o.2.1,o.2.2.1,o.2.2.2]
  omega

theorem coincide8639 {t z L : Nat}
    (a : iterar 16 (origen8639 t)%2^L=z%2^L)
    (v : ReuneIgual L z (z-243)) (h : 243≤z) :
    iterar (16+L) (origen8639 t)=iterar (8+L) (menor8639 t) := by
  have b := (visita8639 t).2.2.2
  rw [Salidas.sumar,Salidas.sumar 8]
  exact (mismaDiferencia (Y:=iterar 8 (menor8639 t)) v (by omega) a).1

theorem trece8639 (u : Nat) :
    iterar 29 (origen8639 (1131+8192*u))=iterar 21 (menor8639 (1131+8192*u)) := by
  apply coincide8639 (L:=13) (z:=2627)
  · rw [(visita8639 _).2.2.1]; omega
  · unfold ReuneIgual; decide +kernel
  · decide

theorem catorce8639 (u : Nat) :
    iterar 30 (origen8639 (8706+16384*u))=iterar 22 (menor8639 (8706+16384*u)) ∧
    iterar 16 (origen8639 (8706+16384*u))%2=0 := by
  constructor
  · apply coincide8639 (L:=14) (z:=8888)
    · rw [(visita8639 _).2.2.1]; omega
    · unfold ReuneIgual; decide +kernel
    · decide
  · rw [(visita8639 _).2.2.1]; omega

#print axioms visita8639
#print axioms trece8639
#print axioms catorce8639
end RamaImpar
