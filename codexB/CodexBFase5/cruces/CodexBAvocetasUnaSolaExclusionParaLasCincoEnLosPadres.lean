import CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso

/- Codex B · R2155 · Avocetas. En cualquier resto de dieciséis
bits un solo corte a 182 sobre la clase excepcional certifica
el mínimo de cinco. Las otras dos clases son simples. -/
namespace CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (exacta repite)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (positivo)
open CodexBAvocetasSepararUnCatalogoEnTresListas (Cubre sitio Alguna)
open CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres (Excepcion cinco)
open CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite (X origen rangos datos simple triple)
open CodexBAvocetasCincoReglasSonElMinimoAlPrimerPaso (alguna tres)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

variable {i a n r s : ℕ}

theorem primer (i a r : ℕ) :
    sitio (X i a) 16 104 r=X i (a+32768*r) := by
  unfold X sitio modulo
  ring

theorem segundo (i s t : ℕ) :
    sitio (X i s) 16 105 t=X i (s+3*32768*t) := by
  unfold X sitio modulo
  ring

theorem temprano (e : i<5) (h : s%3≠0) : Unica (X i s) 16 105 := by
  have p := simple (r:=s%3) e (by omega) (by omega)
  have a : X i s=X i (s%3)+modulo 1 105*(s/3) := by
    have b : X i (s%3+3*(s/3))=X i (s%3)+modulo 1 105*(s/3) := by
      unfold X modulo
      ring
    rwa [Nat.mod_add_div] at b
  rw [a]
  exact positivo p (by decide) le_rfl (dvd_mul_right ..)

theorem tardio (e : i<5) (h : s%3=0) : Unica (X i s) 16 106 := by
  have p := triple (r:=s/3%3) e (by omega)
  have a : X i s=X i (3*(s/3%3))+modulo 1 106*(s/9) := by
    have b : X i (3*(s/3%3)+9*(s/9))=X i (3*(s/3%3))+modulo 1 106*(s/9) := by
      unfold X modulo
      ring
    rwa [show 3*(s/3%3)+9*(s/9)=s by omega] at b
  rw [a]
  exact positivo p (by decide) le_rfl (dvd_mul_right ..)

theorem falla (e : i<5) (h : Libre (X i s) 16 182) : ¬Alguna (X i s) 16 105 := by
  rintro ⟨t,g⟩
  have f := (datos e).2.2.1.trans_le (Nat.le_add_right _ (modulo 1 104*s))
  exact (exacta (x:=X i s) (D:=16) f rangos.2.1).mp
    ((repite (x:=X i s) (D:=16) f rangos.2.1 t).mp g) h

theorem especial (e : i<5) (a : ℕ)
    (h : Libre (X i (a+32768*(a%3))) 16 182) : Excepcion (X i a) 16 104 (a%3) := by
  rw [Excepcion,primer]
  exact falla e h

theorem minimo (e : i<5) (a : ℕ) (h : Libre (X i (a+32768*(a%3))) 16 182) :
    Cubre (X i a) 16 104 n ↔ 5≤n := by
  apply cinco (by omega : a%3<3) (especial e a h)
  · rw [primer]
    apply tres
    intro t _
    rw [segundo]
    exact tardio e (by omega)
  intro t m b
  rw [primer]
  exact alguna (temprano e (by omega))

end CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres
#print axioms CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.primer
#print axioms CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.segundo
#print axioms CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.temprano
#print axioms CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.tardio
#print axioms CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.falla
#print axioms CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.especial
#print axioms CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.minimo
