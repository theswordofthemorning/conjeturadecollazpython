import CodexBAvocetasLasExcepcionesAgotanLosTritos

/- Codex B · R875 · Avocetas. Para D = 3^w, la paridad en D, 3D y 9D equivale a la misma respuesta en todas las unidades menores que 36D. Al pasar por T se cubren también todos los positivos hasta 24D. -/
namespace CodexBAvocetasTresNivelesYTodoElIntervalo
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasDecidirLaListaPorCuatroBits (elige)

open CodexBAvocetasDeLasListasALosDosExtremos (Anula extremos_de_cuatro)
open CodexBAvocetasColumnas (Respeta Invariantes columnas)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)

open CodexBAvocetasLevantarUnaColumnaMixta (cuatro Tres posiciones mezcla)
open CodexBAvocetasReducirTodoElPeriodo (doble)

open CodexBAvocetasDeTresNivelesAUnSalto (Salto recupera)
open CodexBAvocetasCuatroPorImpar (unidad)

open CodexBAvocetasElGiroRecuperaCadaUnidad (todas)

open CodexBAvocetasHastaElDobleDelNivel (Piso Fase menor par mitad doble_piso despliega)
variable {r n : ℕ}

open CodexBAvocetasLaParejaDeLasDosRamasAltas (pareja cuatro_pisos)

open CodexBAvocetasUnaExcepcionConOtroTrito (Excepcion Inicial arriba sube impar)

open CodexBAvocetasLasExcepcionesAgotanLosTritos (propaga)

theorem basta (h : Piso (4*D) f) (e : 3∣D) : Fase D f := by
  intro z p t
  unfold cuatro fila
  simp only [lee]
  rw [h _ p (by omega),h (D+z) (by omega) (by omega),h (2*D+z) (by omega) (by omega),
    h (3*D+z) (by omega) (by omega)]
  simp

theorem siguiente (u : Respeta f) (h : Fase (3^(w+1)) f) (l : Piso (4*3^w) f) :
    Piso (4*3^(w+1)) f := by
  apply propaga u h _ (by omega)
  intro i p t
  rw [pow_succ] at t
  exact l _ p (by omega)

theorem intervalo (u : Respeta f) (c : 0<w) : Tres w f ↔ Piso (36*3^w) f := by
  constructor
  · intro h
    have e : 3∣3^w := dvd_pow_self _ c.ne'
    have o := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=w))
    have t := cuatro_pisos u (h w le_rfl (by omega)) (doble_piso u h c) e o
    have l := siguiente u (h _ (by omega) (by omega) : Fase (3^(w+1)) f) t
    have v := siguiente u (h (w+2) (by omega) le_rfl) l
    rwa [show 4*3^(w+2)=36*3^w by ring] at v
  intro h W b r
  have l : 3^W≤3^(w+2) := Nat.pow_le_pow_right (by decide) r
  rw [pow_add] at l
  exact basta (menor h (by omega)) (dvd_pow_self _ (by omega : W≠0))

theorem todos (u : Respeta f) (h : Piso (36*D) f) (p : 0<x) (l : x≤24*D) : f x=f 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases b : x%2=0
    · exact (par u b).trans (ih _ (by omega) (by omega) (by omega))
    exact (impar u (by omega : x%2=1)).trans (h _ (by omega) (by omega))

end CodexBAvocetasTresNivelesYTodoElIntervalo
#print axioms CodexBAvocetasTresNivelesYTodoElIntervalo.basta
#print axioms CodexBAvocetasTresNivelesYTodoElIntervalo.siguiente
#print axioms CodexBAvocetasTresNivelesYTodoElIntervalo.intervalo
#print axioms CodexBAvocetasTresNivelesYTodoElIntervalo.todos
