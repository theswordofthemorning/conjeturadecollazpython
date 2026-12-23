import CodexBImitaEnCadaSubfamilia
import CodexBDosHuecosDeTritos

/- Codex B · R219. En la coordenada r=(w+1)/4 cada viajero
   de los 6800 padres es ya un valle de las veinte clases
   abiertas. No se supone la llegada de ninguno al 1. -/
namespace CodexBTodoPadreEsValle
open Salidas (T iterar)
open Reinicios (peso alzar)
open CodexBAntesDeDosImpares (toma propia indice)
open CodexBVallesYAltos (Valle Alto Sube)
open CodexBInicioDeUnaSubida (Entra)
open CodexBDocePuentes (sitio)
open CodexBSubidasDesdeVeinte (Abierto)
open CodexBEncuentroDieciseis (viajero en)
open CodexBDosHuecosDeTritos (restos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {w x r s : ℕ}
set_option maxHeartbeats 1650000

theorem bits (p : viajero w) : w%32=7 ∨ w%32=15 ∨ w%32=27 ∨ w%32=31 := by
  have a : ∀ v : Fin 32, 2^5<3^peso 5 v.val → v.val%4=3 →
      v.val=7 ∨ v.val=15 ∨ v.val=27 ∨ v.val=31 := by decide +kernel
  have g := CodexBDieciochoImpares.inicio (en p) (by decide : 0<5) (by decide)
  have k := (alzar 5 (w%32) (w/32)).2
  rw [show w%32+2^5*(w/32)=w by omega] at k
  rw [k] at g
  exact a ⟨w%32,by omega⟩ g (by dsimp;have := (restos p).1;omega)

theorem abierto (p : viajero w) : Abierto (indice w) := by
  have := bits p
  obtain ⟨a,b,c⟩ := restos p
  unfold Abierto Valle Entra Sube indice
  omega

theorem fijo (p : viajero w) : sitio w = indice w := by
  rw [sitio,propia (restos p).1]
  exact CodexBCancelaLaSubida.fija (abierto p).1

theorem mismo_padre (p : viajero w) (t : ℕ) :
    sitio (w+589824*t)=sitio w+147456*t := by
  have q : viajero (w+589824*t) := by
    unfold viajero
    rw [Nat.add_mul_mod_self_left];exact p
  rw [fijo p,fijo q,indice,indice]
  omega

end CodexBTodoPadreEsValle
#print axioms CodexBTodoPadreEsValle.bits
#print axioms CodexBTodoPadreEsValle.abierto
#print axioms CodexBTodoPadreEsValle.fijo
#print axioms CodexBTodoPadreEsValle.mismo_padre
