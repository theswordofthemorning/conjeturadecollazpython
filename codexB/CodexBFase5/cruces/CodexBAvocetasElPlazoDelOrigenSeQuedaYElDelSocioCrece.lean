import CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos

/- Codex B · R2114 · Avocetas. Con fecha propia fija y todo reloj
rival K, una casilla impar con fallos cofinales contiene progresiones
donde K nunca basta, pero en el primer paso propio se tiene una
identidad con reloj lineal en la precisión. -/
namespace CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Huecos Todos negativo incompatibles divide)
open CodexBAvocetasCadaProgresionImparContieneUnaReglaAlPrimerPaso (largo impar)
open CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices (Identidad subfamilia unica)
open CodexBAvocetasSiempreQuedaUnaContinuacionConFallos (sigue)
open CodexBAvocetasLaLongitudCortaNoPuedeEsconderMasTritos (pared)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro)

variable {x D U V K : ℕ}

def Tarde (x D U K : ℕ) :=
  Huecos x D U ∧ ∃k≤9*(U+1),∃y,Identidad x D U k y ∧
    ∀t,¬Dentro (x+modulo D (U+largo U)*t) D K

theorem recibe (a : 1≤D) (l : 1≤U) (b : 2^K<3^U)
    (p : x%2=1) (v : Huecos x D U) (h : borde (max D K)<x) :
    ∃q<3^largo U,Tarde (x+modulo D U*q) D U K := by
  obtain ⟨q,r,k,s,y,g⟩ := subfamilia a p l
  have w := negativo v le_rfl le_rfl (dvd_mul_right (modulo D U) q)
  refine ⟨q,r,w,k,s,y,g,fun t=>?_⟩
  have f := divide (le_refl D) (Nat.le_add_right U (largo U))
  exact pared (negativo w le_rfl le_rfl (dvd_mul_of_dvd_left f t)) b (by omega)

theorem cualquiera (a : 1≤D) (l : 1≤U) (b : 2^K<3^U)
    (p : x%2=1) (v : Huecos x D V) (z : V≤U) (N : ℕ) :
    ∃q≥N,Tarde (x+modulo D V*q) D U K := by
  let n := N+borde (max D K)+1
  have r := negativo v le_rfl le_rfl (dvd_mul_right (modulo D V) n)
  obtain ⟨i,_,w⟩ := sigue r z
  have f := impar a (impar a p V n) V i
  have t : n≤modulo D V*n := Nat.le_mul_of_pos_left _ (by unfold modulo; positivity)
  obtain ⟨q,_,g⟩ := recibe a l b f w (by unfold n at *;omega)
  obtain ⟨m,e⟩ := divide (le_refl D) z
  refine ⟨n+i+m*q,by unfold n;omega,?_⟩
  rwa [e,add_assoc x,add_assoc x,mul_assoc (modulo D V),←mul_add,←mul_add] at g

theorem distintos (a : 1≤D) (s : Tarde x D U K) :
    ¬Todos x D U ∧ Unica x D (U+largo U) := by
  obtain ⟨h,k,_,y,w,_⟩ := s
  exact ⟨incompatibles h,unica a w⟩

end CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece
#print axioms CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece.recibe
#print axioms CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece.cualquiera
#print axioms CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece.distintos
