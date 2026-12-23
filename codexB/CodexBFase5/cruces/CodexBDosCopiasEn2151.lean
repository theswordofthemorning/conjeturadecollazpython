import CodexBEscapeEnUnSoloRecorrido

/- Codex B · R238. Una copia contigua de doce bits que
   vuelve a mayor altura aun con salida menor que 2^12.
   Las dos copias en toda la subfamilia se certifican
   por traslado. La llegada al 1 se certifica para t=0. -/
namespace CodexBDosCopiasEn2151
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBDosBloquesDeParidad (Doble criterio)
open CodexBEncuentroDieciseis (viajero)
set_option maxHeartbeats 1600000
set_option maxRecDepth 50000

def w (t : ℕ) := 2151+589824*(256*t)

theorem padre : viajero 2151 := by unfold viajero;decide +kernel

theorem viaje : iterar 12 2151=10343 ∧ peso 12 2151=9 ∧
    iterar 24 2151=49709 ∧ peso 24 2151=18 ∧ iterar 70 2151=1 := by decide +kernel

theorem primeras : ∀ j : Fin 70, iterar j.val 2151≠1 := by decide +kernel

attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes

theorem parte (t : ℕ) : viajero (w t) := by
  rw [w,viajero,Nat.add_mul_mod_self_left];exact padre

theorem copias (t : ℕ) : iterar 12 (w t)=10343+3^9*(2^12*(9*t)) ∧
    iterar 24 (w t)=49709+3^18*(9*t) ∧ peso 12 (w t)=9 ∧ peso 24 (w t)=18 := by
  have a := alzar 12 2151 (2^12*(9*t))
  have b := alzar 24 2151 (9*t)
  obtain ⟨r,v,k,h,_⟩ := viaje
  rw [show 2151+2^12*(2^12*(9*t))=w t by unfold w;ring,r,v] at a
  rw [show 2151+2^24*(9*t)=w t by unfold w;ring,k,h] at b
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem doble (t : ℕ) : Doble (w t) 12 ∧ w t < iterar 12 (w t) := by
  obtain ⟨a,_,q,_⟩ := copias t
  refine ⟨criterio.mpr ?_,CodexBLongitudDeUnaCopia.sube (by unfold w;omega) (by rw [q];decide)⟩
  rw [a,w]
  unfold Nat.ModEq
  omega

theorem corto : w 0<2^12 ∧ Doble (w 0) 12 ∧ iterar 12 (w 0)≠w 0 ∧ iterar 70 (w 0)=1 :=
  ⟨by decide,(doble 0).1,(doble 0).2.ne',viaje.2.2.2.2⟩

end CodexBDosCopiasEn2151
#print axioms CodexBDosCopiasEn2151.padre
#print axioms CodexBDosCopiasEn2151.viaje
#print axioms CodexBDosCopiasEn2151.primeras
#print axioms CodexBDosCopiasEn2151.copias
#print axioms CodexBDosCopiasEn2151.doble
#print axioms CodexBDosCopiasEn2151.corto

