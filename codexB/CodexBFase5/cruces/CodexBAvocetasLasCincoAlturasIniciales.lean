import CodexBAvocetasDeLasTraslacionesALaBase

/- Codex B · R893 · Avocetas. Todo entero de 2 a 971 baja en a lo sumo 81 pasos de T. Para w entre uno y cinco quedan cubiertas todas las unidades y se elimina la restricción de altura. -/
namespace CodexBAvocetasLasCincoAlturasIniciales
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso)
open CodexBAvocetasCuatroListasParaTresNiveles (Orden salto fila claves)
open CodexBAvocetasLaEleccionDeCincoBits (potencia)
open CodexBAvocetasDecidirLaListaPorCuatroBits (resto)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro posiciones cambio lleva)
open CodexBAvocetasHastaElDobleDelNivel (Fase Piso menor par)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {D d z y i s k v w x r : ℕ} {f g : Fila} {t : Orden} {l : List Orden}

open CodexBAvocetasLasDosFamiliasDeNueveBits (Legal Pide Incidencia traduce)

open CodexBAvocetasUnSoloNivelEnCadaOrden (Bien localiza igual)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasDeTresNivelesAUnSalto (Salto)
open CodexBAvocetasElGiroRecuperaCadaUnidad (todas)

open CodexBAvocetasLasDosTraslaciones (Corto Largo ambos)
open CodexBAvocetasUnaExcepcionConOtroTrito (Inicial impar)
open CodexBAvocetasLasExcepcionesAgotanLosTritos (propaga)
open CodexBAvocetasTresNivelesYTodoElIntervalo (basta todos)

open CodexBAvocetasDeLasTraslacionesALaBase (unica)

def cae (x : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y<x)
  | n+1, y => decide (y<x) || cae x n (T y)

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

theorem base : ∀ x<972, x≤1 ∨ cae x 81 x=true := by decide +kernel

theorem baja (u : Respeta f) (a : 0<y) (h : cae x k y=true) :
    ∃ z, 0<z ∧ z<x ∧ f y=f z := by
  induction k generalizing y with
  | zero =>
    exact ⟨y,a,of_decide_eq_true h,rfl⟩
  | succ k ih =>
    rw [cae,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with p|p
    · exact ⟨y,a,p,rfl⟩
    have t : 0<T y := by rw [T];split <;> omega
    obtain ⟨z,b,c,r⟩ := ih t p
    have e : f y=f (T y) := by
      by_cases h : y%2=0
      · rw [T,ite_eq_left h]
        exact par u h
      rw [T,ite_eq_right h]
      exact impar u (by omega)
    exact ⟨z,b,c,e.trans r⟩

theorem primeros (u : Respeta f) (a : 0<x) (p : x<972) : f x=f 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases base x p with r|r
    · rw [show x=1 by omega]
    obtain ⟨z,b,c,e⟩ := baja u a r
    exact e.trans (ih z c b (by omega))

theorem fase (C : Incidencia) (u : Respeta f) (b : 0<w) :
    Fase (3^w) f ↔ Piso (4*3^w) f := by
  by_cases e : 6≤w
  · exact unica C u e
  have l : 3^w≤3^5 := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨fun _ _ p t=>primeros u (by omega) (by omega),
    fun h=>basta h (dvd_pow_self _ b.ne')⟩

end CodexBAvocetasLasCincoAlturasIniciales
#print axioms CodexBAvocetasLasCincoAlturasIniciales.base
#print axioms CodexBAvocetasLasCincoAlturasIniciales.baja
#print axioms CodexBAvocetasLasCincoAlturasIniciales.primeros
#print axioms CodexBAvocetasLasCincoAlturasIniciales.fase
