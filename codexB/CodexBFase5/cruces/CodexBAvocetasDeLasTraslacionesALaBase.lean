import CodexBAvocetasLasDosTraslaciones

/- Codex B · R892 · Avocetas. Los casos pares y 1 módulo 4 bajan por el mapa. El resto baja 4D por la segunda traslación. El intervalo inicial se extiende hasta 324D. -/
namespace CodexBAvocetasDeLasTraslacionesALaBase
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

theorem arranque (u : Respeta f) (h : Corto (3^w) f) (b : 0<w) :
    Piso (4*3^w) f := by
  have e : 3∣3^w := dvd_pow_self _ b.ne'
  have t : 0<3^w := by positivity
  have j : Salto (3^w) f := fun i p l=>h i p (by omega)
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro p c
    by_cases a : x<3^w
    · exact todas u j b p a
    have g := h (x-3^w) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : 3^w≤x)] at g
    exact g.symm.trans (ih _ (by omega) (by omega) (by omega))

theorem retrocede (u : Respeta f) (h : Piso (4*D) f) (a : Largo D f)
    (e : 3∣D) : Piso (324*D) f := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro p c
    by_cases r : x<4*D
    · exact h _ p r
    by_cases v : x%2=0
    · exact (par u v).trans (ih _ (by omega) (by omega) (by omega))
    by_cases j : x%4=1
    · have l := (impar u (by omega : x%2=1)).trans
        (par u (by omega : ((3*x+1)/2)%2=0))
      exact l.trans (ih _ (by omega) (by omega) (by omega))
    have l := a (x-4*D) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : 4*D≤x)] at l
    exact l.symm.trans (ih _ (by omega) (by omega) (by omega))

theorem inicio (C : Incidencia) (u : Respeta f) (h : Fase (3^(w+5)) f) (b : 0<w) :
    Inicial (3^(w+5)) f := by
  obtain ⟨a,l⟩ := ambos C u h b
  have g := retrocede u (arranque u a b) l (dvd_pow_self _ b.ne')
  intro x p t
  rw [pow_add] at t
  exact g _ p (by omega)

theorem unica (C : Incidencia) (u : Respeta f) (b : 6≤w) :
    Fase (3^w) f ↔ Piso (4*3^w) f := by
  obtain ⟨r,rfl⟩ : ∃ r, w=r+5 := ⟨w-5,by omega⟩
  exact ⟨fun h=>propaga u h (inicio C u h (by omega)) (by omega),
    fun h=>basta h (dvd_pow_self _ (by omega : r+5≠0))⟩

end CodexBAvocetasDeLasTraslacionesALaBase
#print axioms CodexBAvocetasDeLasTraslacionesALaBase.arranque
#print axioms CodexBAvocetasDeLasTraslacionesALaBase.retrocede
#print axioms CodexBAvocetasDeLasTraslacionesALaBase.inicio
#print axioms CodexBAvocetasDeLasTraslacionesALaBase.unica
