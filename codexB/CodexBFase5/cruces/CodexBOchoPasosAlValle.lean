import CodexBCuatroClasesQueImitan

/- Codex B · R216. En ocho pasos desde 1024h+31 se alcanza
   el entero 4(729h+23)−1. Se conoce el enlace exacto entre
   los representantes, incluso si el inicial no es un valle. -/
namespace CodexBOchoPasosAlValle
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBAntesDeDosImpares (toma sigue indice valor propia)
open CodexBVallesYAltos (Valle)
open CodexBCancelaLaSubida (normal)
open CodexBDocePuentes (Puente sitio)
open CodexBSubidasDesdeVeinte (Abierto)
open CodexBCuatroClasesQueImitan (Cuatro hereda)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a b h k r s x y : ℕ}
set_option maxHeartbeats 1600000

def inicio (h : ℕ) := 1024*h+31
def destino (h : ℕ) := 729*h+23

theorem ocho (h : ℕ) :
    iterar 8 (inicio h)=valor (destino h) ∧ peso 8 (inicio h)=6 := by
  have k : iterar 8 31=91 ∧ peso 8 31=6 := by decide +kernel
  rw [show inicio h=31+2^8*(4*h) by unfold inicio;omega,(alzar ..).1,(alzar ..).2,k.1,k.2,
      valor,destino,ite_eq_right (by omega)]
  omega

theorem letra (g : Cuatro b) (p : h%8=(b+1)%8) :
    destino h≡b [MOD 72] ∧ Cuatro (destino h) := by
  have t := g.2
  have e : destino h≡b [MOD 72] := by unfold Nat.ModEq destino;omega
  exact ⟨e,hereda g.1 e,by unfold destino;omega⟩

theorem entrada (h : ℕ) : toma (inicio h)=8*(32*h+1) := by
  unfold inicio
  rw [propia (by omega),indice];omega

theorem puente (g : Valle (destino h)) : Puente (sitio (inicio h)) (destino h) := by
  let k := 27*(32*h+1)
  have t : sigue k=destino h := by
    rw [show k=32*(27*h)+27 by unfold k;omega,CodexBAlturaLibre.cumbre,destino]
    omega
  have q := (CodexBAlturaLibre.suelta (by unfold k;omega : k%3=0) (by unfold k;omega)
    (by rw [t];exact g)).1
  rw [t] at q
  rw [sitio,entrada,←show normal k=normal (8*(32*h+1)) from
    CodexBCincoEntradasAValles.levanta 3 (32*h+1) (by omega)]
  exact q

theorem control (b : ℕ) : inicio ((b+1)%8)<8192 := by unfold inicio;omega

theorem descompone (g : y%8192 = inicio ((b+1)%8)) :
    ∃ h, y = inicio h ∧ h%8=(b+1)%8 := by
  refine ⟨8*(y/8192)+(b+1)%8,?_,by omega⟩
  unfold inicio at *
  omega

end CodexBOchoPasosAlValle
#print axioms CodexBOchoPasosAlValle.ocho
#print axioms CodexBOchoPasosAlValle.letra
#print axioms CodexBOchoPasosAlValle.entrada
#print axioms CodexBOchoPasosAlValle.puente
#print axioms CodexBOchoPasosAlValle.descompone
