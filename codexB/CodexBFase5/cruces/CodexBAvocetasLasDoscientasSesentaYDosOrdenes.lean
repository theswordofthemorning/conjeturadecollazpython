import CodexBAvocetasSeguirUnaExcepcionConcreta

/- Codex B · R883 · Avocetas. El menú de órdenes con su cociente tiene 262 elementos distintos. La etiqueta guarda además el salto de nivel y los cinco bits de la escala y la posición. -/
namespace CodexBAvocetasLasDoscientasSesentaYDosOrdenes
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

open CodexBAvocetasDosNivelesRecuperanElAnterior (ocho)
variable {t : Orden}

open CodexBAvocetasLaReglaExactaDeUnaColumna (nivel sitio valor suma identidad activa)

open CodexBAvocetasSeguirUnaExcepcionConcreta (Columna Falla Sigue siguiente)
variable {A B : Columna}

def ordenes : Finset (ℕ × Orden) :=
  ((List.range 8).flatMap fun r=>(banco r).flatten.map fun t=>(r,t)).toFinset

set_option maxHeartbeats 4000000

theorem tamano : ordenes.card=262 := by decide +kernel

theorem miembro (s : Sigue A B r t) : (r,t)∈ordenes := by
  obtain ⟨p,_,_,_,⟨l,h,_,b⟩,_⟩ := s
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr p,
    List.mem_map.mpr ⟨t,List.mem_flatten.mpr ⟨l,h,b⟩,rfl⟩⟩)

abbrev Etiqueta := (↥ordenes) × Fin 3 × Fin 32 × Fin 32

def Paso (A B : Columna) (e : Etiqueta) :=
  Sigue A B e.1.val.1 e.1.val.2 ∧ A.1+1≤B.1 ∧ B.1≤A.1+2 ∧
  B.1-A.1=e.2.1.val ∧ 3^A.1%32=e.2.2.1.val ∧ A.2%32=e.2.2.2.val

theorem prolonga (u : Respeta f) (h : Falla f A) :
    ∃ B : Columna, Falla f B ∧ ∃ e, Paso A B e := by
  obtain ⟨b,q,o,g,r,t,v⟩ := siguiente u h
  exact ⟨b,q,(⟨(r,t),miembro v⟩,⟨b.1-A.1,by omega⟩,
    ⟨3^A.1%32,by omega⟩,⟨A.2%32,by omega⟩),v,o,g,rfl,rfl,rfl⟩

end CodexBAvocetasLasDoscientasSesentaYDosOrdenes
#print axioms CodexBAvocetasLasDoscientasSesentaYDosOrdenes.tamano
#print axioms CodexBAvocetasLasDoscientasSesentaYDosOrdenes.miembro
#print axioms CodexBAvocetasLasDoscientasSesentaYDosOrdenes.prolonga
