import CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente

/- Codex B · R2097 · Avocetas. Al olvidar el veto hasta 24 crece mucho la clase. Llevada a la fecha 16, su igualdad cumple el criterio de F4-76. -/
namespace CodexBAvocetasElMismoSocioYaLoContabaLaCribaTernaria
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres (Enlace une)
open CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente (X W Y)
set_option maxRecDepth 8192

def inicio (u : ℕ) := 107007+589824*(2187*u)
def medio (u : ℕ) := 112731+2^24*3^4*u
def socio (u : ℕ) := 89071+2^30*u

theorem cadena (u : ℕ) :
    0<socio u ∧ socio u < inicio u ∧ inicio u<medio u ∧
    iterar 11 (inicio u)=iterar 19 (medio u) ∧ iterar 4 (medio u)=iterar 10 (socio u) ∧
    iterar 11 (inicio u)=iterar 25 (socio u) := by
  have a : Enlace 107007 (589824*2187) 11 112731 (2^24*3^4) 19 := by
    unfold Enlace
    decide +kernel
  have b : Enlace 112731 (2^24*3^4) 4 89071 (2^30) 10 := by
    unfold Enlace
    decide +kernel
  have c : Enlace 107007 (589824*2187) 11 89071 (2^30) 25 := by
    unfold Enlace
    decide +kernel
  unfold inicio medio socio
  rw [← Nat.mul_assoc]
  exact ⟨by omega,by omega,by omega,une a u,une b u,une c u⟩

theorem criba (u : ℕ) :
    peso 16 (inicio u)=14 ∧ peso 30 (socio u)=23 ∧
    iterar 16 (inicio u)=iterar 30 (socio u) ∧ 0<socio u ∧ socio u < inicio u ∧
    23≤14+2+7 ∧ 2^30*3^(14+2+7-23)≤589824*3^7 := by
  obtain ⟨p,q,_,_,_,z⟩ := cadena u
  refine ⟨?_,?_,?_,p,q,by decide,by decide⟩
  · unfold inicio
    rw [show 589824*(2187*u)=2^16*(3^9*u) by ring,(Reinicios.alzar ..).2]
    decide +kernel
  · unfold socio
    rw [(Reinicios.alzar ..).2]
    decide +kernel
  · rw [show 16=11+5 by decide,show 30=25+5 by decide,Salidas.sumar,Salidas.sumar,z]

theorem contiene (t : ℕ) :
    X t=inicio (2^8*3^15*t) ∧ W t=medio (2^8*3^15*t) ∧ Y t=socio (2^8*3^15*t) := by
  unfold X W Y inicio medio socio
  constructor
  · ring
  constructor <;> ring

end CodexBAvocetasElMismoSocioYaLoContabaLaCribaTernaria
#print axioms CodexBAvocetasElMismoSocioYaLoContabaLaCribaTernaria.cadena
#print axioms CodexBAvocetasElMismoSocioYaLoContabaLaCribaTernaria.criba
#print axioms CodexBAvocetasElMismoSocioYaLoContabaLaCribaTernaria.contiene
