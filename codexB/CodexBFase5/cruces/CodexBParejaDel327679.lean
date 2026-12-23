import CodexBUnaTachaduraEnCadaPadre

/- Codex B · Pareja corta entre dos mínimos del método antiguo.
   La reunión se comprueba directamente en las fechas 1 y 28. -/
namespace CodexBParejaDel327679
open Salidas (iterar T)
open Reinicios (alzar peso)
open CodexBArranque (P)
open CodexBRedDeOmar (Minima)
open CodexBRedDePlazo (toca grupo)
open CodexBEncuentroDieciseis (viajero)
open CodexBCortesPorPadre (unidades)
open CodexBAisladoDeLasUves (despejado sin_entrada)
open CodexBDescartaPorPadre (inmediato)
open CodexBUltimoBrazo (V)
open CodexBParejasDeSubfamilias (tacha)
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000

def X (n : ℕ) := P 327679 (3^17*n)
def Y (n : ℕ) := P 347839 (15+2^27*3^3*n)

theorem cuentas :
    T 327679=491519 ∧ iterar 28 9195199=491519 ∧ peso 28 9195199=15 ∧
    unidades 327679=0 ∧ unidades 347839=0 ∧
    despejado 729 327679=true ∧ despejado 729 9195199=true := by decide +kernel

theorem padres : viajero 327679 ∧ viajero 9195199 := by
  unfold viajero
  decide +kernel

attribute [local irreducible] iterar peso T QuinceMenos.pendientes unidades
theorem antiguos {x y : ℕ} (h : viajero x) (a : unidades (x%589824)=0)
    (b : despejado 729 x=true) (c : x%589824=y%589824) (e : V x%729=V y%729) :
    viajero y ∧ Minima y := by
  refine ⟨by rw [viajero,←c];exact h,?_⟩
  exact (inmediato (by rwa [←c])).mpr (sin_entrada b (by decide) e)

theorem conserva (n : ℕ) : (viajero (X n) ∧ Minima (X n)) ∧ (viajero (Y n) ∧ Minima (Y n)) := by
  obtain ⟨_,_,_,a,b,c,d⟩ := cuentas
  unfold X Y P
  constructor
  · exact antiguos padres.1 a c (by omega) (by unfold V;omega)
  exact antiguos padres.2 b d (by omega) (by unfold V;omega)

theorem encuentro (n : ℕ) : T (X n)=491519+2^15*3^20*n ∧ iterar 28 (Y n)=T (X n) := by
  have g := (alzar 1 327679 (2^15*3^19*n)).1
  rw [show peso 1 327679=1 by decide +kernel,iterar,iterar,iterar,iterar,cuentas.1] at g
  have h := (alzar 28 9195199 (2^15*3^5*n)).1
  rw [cuentas.2.1,cuentas.2.2.1] at h
  rw [show X n=327679+2^1*(2^15*3^19*n) by unfold X P;ring,
      show Y n=9195199+2^28*(2^15*3^5*n) by unfold Y P;ring,g,h]
  constructor <;> ring

theorem elimina (n : ℕ) : Minima (X n) ∧ toca 28 (X n) (Y n) ∧ tacha (X n) (Y n) := by
  obtain ⟨⟨u,m⟩,v,t⟩ := conserva n
  have l : X n<Y n := by unfold X Y P;omega
  have a : toca 28 (X n) (Y n) :=
    ⟨u,v,1,by decide,28,le_rfl,by rw [iterar,iterar];exact (encuentro n).2.symm⟩
  have e := CodexBVentanaPorCortes.aumenta (by decide : 28≤44)
    (show grupo 28 (X n) (Y n) from .rel _ _ a)
  refine ⟨m,a,u,v,t,l,e,fun g=>l.not_ge (g _ (.symm _ _ e)),?_⟩
  exact CodexBCincoDescartes.descarta (by unfold X P;omega) l
    (CodexBVentanaPorCortes.misma (.symm _ _ e))

end CodexBParejaDel327679
#print axioms CodexBParejaDel327679.cuentas
#print axioms CodexBParejaDel327679.conserva
#print axioms CodexBParejaDel327679.encuentro
#print axioms CodexBParejaDel327679.elimina
