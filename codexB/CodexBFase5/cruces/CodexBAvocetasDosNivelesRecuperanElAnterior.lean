import CodexBAvocetasTransportarHastaLosDosSiguientes

/- Codex B · R880 · Avocetas. Para el paso 3^w basta el tablero de los dos pasos siguientes. Se aplica una de veinticuatro cancelaciones a 8x y se retiran tres pasos pares. -/
namespace CodexBAvocetasDosNivelesRecuperanElAnterior
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

open CodexBAvocetasCuatroListasParaTresNiveles
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {l : List Orden}

open CodexBAvocetasBorrarLasParejasDeIndices (reduce conserva)
variable {r m N : ℕ}

open CodexBAvocetasVeinticuatroListasHaciaAtras (banco resultado)

open CodexBAvocetasLaEleccionDeCincoBits (Admitida Sirve finita potencia)
open CodexBAvocetasDecidirLaListaPorCuatroBits (resto)

open CodexBAvocetasCincoBitsBastanParaTodaPotencia (elige)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasReflejo (interior)
open CodexBAvocetasDeLaLlegadaAlTablero (sigue)
open CodexBTrazo (Trazo)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro Tres posiciones cambio lleva)
open CodexBAvocetasHastaElDobleDelNivel (Fase Piso menor)
open CodexBAvocetasTresNivelesYTodoElIntervalo (intervalo todos)

open CodexBAvocetasTransportarHastaLosDosSiguientes (Dos varias)
open CodexBAvocetasCuatroPorImpar (ceros)

theorem ocho (u : Respeta f) (x D : ℕ) : cuatro f (8*D) (8*x)=cuatro f D x := by
  have t := lleva u (ceros 3 x) D
  rwa [pow_zero,one_mul] at t

theorem baja (u : Respeta f) (h : Dos w f) (c : 0<w) : Fase (3^w) f := by
  intro x p b
  let r := 8*x/3^w
  let z := 8*x%3^w
  have a : r<8 := (Nat.div_lt_iff_lt_mul (by positivity : 0<3^w)).mpr (by omega)
  have e : 3^w*r+z=8*x := Nat.div_add_mod _ _
  have t : z<3^w := Nat.mod_lt _ (by positivity)
  have v : z%3≠0 := by
    have : 3∣3^w*r := dvd_mul_of_dvd_left (dvd_pow_self _ c.ne') _
    omega
  obtain ⟨l,i,s⟩ := elige a e
  have g := resultado a i (varias u h c v t s)
  rwa [cambio,e,ocho u] at g

theorem tres (u : Respeta f) (c : 0<w) : Dos w f ↔ Tres w f := by
  constructor
  · intro h W l g
    rcases (show W=w ∨ W=w+1 ∨ W=w+2 by omega) with rfl|rfl|rfl
    · exact baja u h c
    · exact h.1
    exact h.2
  exact fun h=>⟨h _ (by omega) (by omega),h _ (by omega) (by omega)⟩

theorem dos (u : Respeta f) (c : 0<w) : Dos w f ↔ Piso (36*3^w) f :=
  (tres u c).trans (intervalo u c)

theorem persiste (u : Respeta f) (c : 0<w) (h : ¬Fase (3^w) f) :
    ¬Fase (3^(w+1)) f ∨ ¬Fase (3^(w+2)) f := by
  by_cases l : Fase (3^(w+1)) f
  · exact Or.inr (fun g=>h (baja u ⟨l,g⟩ c))
  exact Or.inl l

end CodexBAvocetasDosNivelesRecuperanElAnterior
#print axioms CodexBAvocetasDosNivelesRecuperanElAnterior.ocho
#print axioms CodexBAvocetasDosNivelesRecuperanElAnterior.baja
#print axioms CodexBAvocetasDosNivelesRecuperanElAnterior.tres
#print axioms CodexBAvocetasDosNivelesRecuperanElAnterior.dos
#print axioms CodexBAvocetasDosNivelesRecuperanElAnterior.persiste
