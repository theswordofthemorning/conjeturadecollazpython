import CodexBAvocetasNingunaPlantillaAdmiteDosSubreglas

/- Codex B · R2144 · Avocetas. Tras fijar los dieciséis bits, una
ausencia hasta 98 da la clasificación completa de subprogresiones
en cualquier cola. El paso admite regla si y sólo si lo divide tres. -/
namespace CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres
open Salidas (iterar)
open CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita (Libre antes)
open CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad (exacta repite)
open CodexBAvocetasElRelojProlongadoDivideLaPendiente (Unica modulo)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita)
open CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres (Subregla)
open CodexBAvocetasDosSubprogresionesSiempreDejanUnResto (trito fuera)
open CodexBAvocetasElMismoPerfilEnCadaColaDeLaProgresion (Todos)
open CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes (origen X Y datos rango todos filas)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def P (i a t : ℕ) := X i (a+32768*t)

theorem traslada (i a u m t : ℕ) :
    P i a u+modulo 16 52*m*t=P i a (u+m*t) := by
  unfold P X modulo
  ring

variable {i a b c u v d k : ℕ}

theorem cubre (e : i<5) (a u : ℕ) : Todos (P i a u) 16 52 := by
  intro t
  rw [show P i a u+modulo 16 52*t=P i a (u+1*t) by
    simpa only [mul_one] using traslada i a u 1 t]
  exact ⟨85,1,by decide,85,le_rfl,_,(todos e _).2⟩

theorem ninguna (e : i<5) (h : Libre (X i a) 16 98) (u : ℕ) :
    ¬Unica (P i a u) 16 52 := by
  have f := (datos e).2.1.trans_le (Nat.le_add_right _ (modulo 1 52*a))
  have s : P i a u=X i a+modulo 16 52*u := by
    unfold P X modulo
    ring
  rw [s,repite (x:=X i a) (D:=16) f rango]
  exact fun g=>(exacta (x:=X i a) (D:=16) f rango).mp g h

theorem demora (e : i<5) (h : Libre (X i a) 16 98) (u : ℕ)
    (l : d≤16) (m : k≤d+83) : ¬Cita (P i a u) d k := by
  have f := (datos e).1.trans_le (Nat.le_add_right _ (modulo 1 52*(a+32768*u)))
  exact antes (K:=83)
    (CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.libre f rango (ninguna e h u)) l m

theorem regla (e : i<5) (h : Libre (X i a) 16 98) (u : ℕ) (p : 0<b) :
    Subregla (P i a u) 16 52 b ↔ 3 ∣ b := by
  refine ⟨trito p (ninguna e h u),?_⟩
  rintro ⟨q,rfl⟩
  refine ⟨1,by decide,85,Y i (a+32768*u),2^100*q,fun t=>?_⟩
  have z : Y i (a+32768*(u+3*q*t))=Y i (a+32768*u)+2^100*q*t := by
    rw [mul_assoc 3,filas]
    ring
  rw [traslada,←z]
  exact todos e _

theorem dos (e : i<5) (h : Libre (X i a) 16 98) (p : 0<b) (q : 0<c)
    (f : Subregla (P i a u) 16 52 b) (g : Subregla (P i a v) 16 52 c) :
    ∃r<3,∀t m n : ℕ,r+3*t≠u+b*m ∧ r+3*t≠v+c*n :=
  fuera ((regla e h u p).mp f) ((regla e h v q).mp g) u v

end CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres
#print axioms CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.traslada
#print axioms CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.cubre
#print axioms CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.ninguna
#print axioms CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.demora
#print axioms CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.regla
#print axioms CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.dos
