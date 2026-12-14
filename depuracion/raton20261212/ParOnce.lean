/- Transporte del primer candidato dentro de la progresión 15k+11. -/
import FamiliaOnce

namespace Ramas
open Salidas Copa TresUnos SaltoTrece

def grande (v : Nat) := 960*v+506
def chico (v : Nat) := 135*v+71

theorem imagenes (v : Nat) :
    iterar 6 (9*grande v+2) = 9*chico v+2 := by
  unfold grande chico
  rw [show 9*(960*v+506)+2=4556+2^6*(135*v) by omega, trasladar,
      show iterar 6 4556=641 by decide,show peso 6 4556=2 by decide]
  omega

theorem originales (u : Nat) :
    iterar 8 (grande (4*u+1)) = 405*u+155 ∧
    iterar 2 (chico (4*u+1)) = 405*u+155 := by
  unfold grande chico
  rw [show 960*(4*u+1)+506=1466+2^8*(15*u) by omega,
      show 135*(4*u+1)+71=206+2^2*(135*u) by omega, trasladar,trasladar,
      show iterar 8 1466=155 by decide,show peso 8 1466=3 by decide,
      show iterar 2 206=155 by decide,show peso 2 206=1 by decide]
  omega

theorem transportar_primero (u : Nat) :
    let a := 3840*u+1466
    let b := 540*u+206
    a%15=11 ∧ b%15=11 ∧ b<a ∧ (Junta a (9*a+2) ↔ Junta b (9*b+2)) := by
  dsimp only
  have hg : 3840*u+1466=grande (4*u+1) := by unfold grande; omega
  have hc : 540*u+206=chico (4*u+1) := by unfold chico; omega
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [hg,hc]
  have hp := originales u
  have h1 : Junta (grande (4*u+1)) (chico (4*u+1)) :=
    ⟨8,2,hp.1.trans hp.2.symm⟩
  have h2 : Junta (9*grande (4*u+1)+2) (9*chico (4*u+1)+2) :=
    ⟨6,0,imagenes _⟩
  exact ⟨fun h => trans (vuelta h1) (trans h h2),
         fun h => trans h1 (trans h (vuelta h2))⟩

theorem familia_63 (u : Nat) :
    iterar 8 (3840*u+63) = 10935*u+182 ∧
    iterar 6 (2880*u+47) = 10935*u+182 := by
  rw [show 3840*u+63=63+2^8*(15*u) by omega,
      show 2880*u+47=47+2^6*(45*u) by omega,trasladar,trasladar,
      show iterar 8 63=182 by decide,show peso 8 63=6 by decide,
      show iterar 6 47=182 by decide,show peso 6 47=5 by decide]
  omega

#print axioms imagenes
#print axioms originales
#print axioms transportar_primero
#print axioms familia_63

theorem puente_63 (v : Nat)
    (hg : Junta (grande v) (9*grande v+2)) (hc : Junta (chico v) (9*chico v+2)) :
    Junta (120*v+63) (90*v+47) := by
  have he : Junta (120*v+63) (grande v) := by
    refine ⟨1,4,?_⟩
    unfold grande
    simp only [iterar]
    rw [paso (x:=120*v+63) (180*v+95) (by omega),
        paso (x:=960*v+506) (480*v+253) (by omega),
        paso (x:=480*v+253) (720*v+380) (by omega),
        paso (x:=720*v+380) (360*v+190) (by omega), paso (180*v+95) (by omega)]
  have hf : Junta (90*v+47) (chico v) := by
    refine ⟨1,0,?_⟩
    unfold chico
    simp only [iterar]
    exact paso _ (by omega)
  have hi : Junta (9*grande v+2) (9*chico v+2) := ⟨6,0,imagenes _⟩
  exact trans (trans he hg) (trans hi (vuelta (trans hf hc)))

#print axioms puente_63
end Ramas
