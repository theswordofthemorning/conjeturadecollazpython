import CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun

/- Codex B · R2096 · Avocetas. El primer adelanto observado entre los 446 persiste en una progresión. El mismo menor llega con dos enlaces hasta diecinueve y en directo a los veinticinco. -/
namespace CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente
open Salidas (iterar)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro)
open CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres (Tres Enlace Ventaja persiste une)
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def X (t : ℕ) := 107007+2^24*3^24*t
def W (t : ℕ) := 112731+2^32*3^19*t
def Y (t : ℕ) := 89071+2^38*3^15*t

theorem ficha : Tres 24 107007 112731 89071 11 19 4 10
    (2^24*3^24) (2^32*3^19) (2^38*3^15) := by
  unfold Tres Enlace
  decide +kernel

theorem adelanto (t : ℕ) :
    X t%589824=107007 ∧ W t%589824=112731 ∧ Y t%589824=89071 ∧
    0<Y t ∧ Y t<X t ∧ X t<W t ∧
    iterar 11 (X t)=iterar 19 (W t) ∧ iterar 4 (W t)=iterar 10 (Y t) ∧
    iterar 11 (X t)=iterar 25 (Y t) ∧ ¬Dentro (X t) 24 24 ∧ Dentro (X t) 25 25 := by
  obtain ⟨_,_,_,a,b,c,_,_,_,_,p,q,r,s,u,v,_⟩ := persiste ficha t
  have z : Enlace 107007 (2^24*3^24) 11 89071 (2^38*3^15) 25 := by
    unfold Enlace
    decide +kernel
  exact ⟨a,b,c,p,q,r,s,u,une z t,v,11,by decide,25,le_rfl,Y t,q,(une z t).symm⟩

theorem comun (t : ℕ) :
    X (2^77*3^234*t)=107007+2^101*3^258*t ∧
    W (2^77*3^234*t)=112731+2^109*3^253*t ∧
    Y (2^77*3^234*t)=89071+2^115*3^249*t := by
  unfold X W Y
  rw [← Nat.mul_assoc,← Nat.mul_assoc (2^32*3^19),← Nat.mul_assoc (2^38*3^15)]
  exact ⟨rfl,rfl,rfl⟩

end CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente
#print axioms CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente.ficha
#print axioms CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente.adelanto
#print axioms CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente.comun
