import CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres

/- Codex B · R2156 · Avocetas. El retraso óptimo en la progresión
de cada padre vale exactamente 166, salvo una cifra de cada tres en
la que sube a 168. El mismo corte controla todos los índices. -/
namespace CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (modulo Unica)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (Rango exacta)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre antes)
open CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve (libre)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (borde)
open CodexBAvocetasSepararUnCatalogoEnTresListas (sitio Alguna)
open CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia (Optimo)
open CodexBAvocetasCincoSonNecesariasCuandoUnHijoPideTres (niega)
open CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite (X origen rangos datos)
open CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres (especial primer segundo temprano tardio)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

variable {x D U K i a : ℕ}

theorem alto (e : i<5) : borde 184<origen i := by interval_cases i <;> decide +kernel

attribute [local irreducible] CodexBAvocetasCompararDosRelojesEnCualquierOrden.borde

theorem fijo (r : Rango K U) (s : Rango (K+2) (U+1))
    (f : ¬Unica x D U) (g : Unica x D (U+1))
    (p : borde (D+K+1)<x) (q : borde (D+(K+2))<x) :
    Optimo x D (K+2) := by
  have l := libre p r f
  have u := (exacta q s).mp g
  unfold Libre at u
  push Not at u
  obtain ⟨k,t,h⟩ := u
  have v : D+K+1<k := lt_of_not_ge fun j=>l k j h
  refine ⟨by rwa [show D+(K+2)=k by omega],?_⟩
  intro d j b c
  exact antes (K:=K+1) (by rw [←add_assoc];exact l) b (by omega)

theorem reloj (e : i<5) (a : ℕ) (h : Libre (X i (a+32768*(a%3))) 16 182)
    (t : ℕ) : Optimo (sitio (X i a) 16 104 t) 16 (if t%3=a%3 then 168 else 166) := by
  have f := especial e a h
  have p := Nat.le_add_right (origen i) (modulo 1 104*(a+32768*t))
  have q := (datos e).2.2.1.trans_le p
  split <;> rename_i l
  · have g : ¬Unica (sitio (X i a) 16 104 t) 16 105 := by
      intro b
      apply f
      refine ⟨t/3,?_⟩
      rw [primer,segundo]
      rw [primer] at b
      rwa [show a+32768*(a%3)+3*32768*(t/3)=a+32768*t by omega]
    rw [primer] at g ⊢
    exact fijo (D:=16) (x:=X i (a+32768*t)) rangos.2.1 rangos.2.2 g (tardio e (by omega))
      ((datos e).2.2.2.1.trans_le p) (by
        have u := alto e
        exact u.trans_le p)
  have g : ¬Unica (sitio (X i a) 16 104 t) 16 104 := fun b=>niega f ⟨t,b⟩
  rw [primer] at g ⊢
  exact fijo (D:=16) (x:=X i (a+32768*t)) rangos.1 rangos.2.1 g (temprano e (by omega))
    ((datos e).2.2.2.2.1.trans_le p) q

end CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos
#print axioms CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos.alto
#print axioms CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos.fijo
#print axioms CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos.reloj
