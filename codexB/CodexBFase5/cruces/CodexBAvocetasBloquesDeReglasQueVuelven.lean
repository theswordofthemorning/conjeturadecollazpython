import CodexBAvocetasLasDoscientasSesentaYDosOrdenes

/- Codex B · R884 · Avocetas. De cualquier fallo sale una cadena de fallos con alturas estrictamente crecientes. Para cada longitud hay un bloque de etiquetas que se repite infinitas veces en esa misma cadena. -/
namespace CodexBAvocetasBloquesDeReglasQueVuelven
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

open CodexBAvocetasLasDoscientasSesentaYDosOrdenes (Etiqueta Paso prolonga)
attribute [local irreducible] CodexBAvocetasLasDoscientasSesentaYDosOrdenes.ordenes

def Cadena (f : Fila) (C : ℕ → Columna) (E : ℕ → Etiqueta) :=
  (∀ n, Falla f (C n)) ∧ ∀ n, Paso (C n) (C (n+1)) (E n)

def Vuelve (E : ℕ → Etiqueta) (m : ℕ) (b : Fin m → Etiqueta) :=
  ∀ H, ∃ n>H, ∀ i : Fin m, E (n+i.val)=b i

theorem camino (u : Respeta f) (h : Falla f A) :
    ∃ C E, C 0=A ∧ Cadena f C E := by
  have g (a : {x // Falla f x}) :
      ∃ b : {x // Falla f x}, ∃ e, Paso a.val b.val e := by
    obtain ⟨b,q,e,r⟩ := prolonga u a.property
    exact ⟨⟨b,q⟩,e,r⟩
  choose T L p using g
  let X (n : ℕ) := T^[n] (⟨A,h⟩ : {x // Falla f x})
  refine ⟨fun n=>(X n).val,fun n=>L (X n),rfl,fun n=>(X n).property,?_⟩
  intro n
  have a : X (n+1)=T (X n) := Function.iterate_succ_apply' ..
  simp only [a]
  exact p _

theorem escala {C : ℕ → Columna} {E : ℕ → Etiqueta} (g : Cadena f C E) (n : ℕ) :
    (C 0).1+n≤(C n).1 ∧ (C n).1≤(C 0).1+2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := (g.2 n).2.1
    have b := (g.2 n).2.2.1
    omega

theorem repite (E : ℕ → Etiqueta) (m : ℕ) : ∃ b, Vuelve E m b := by
  let u (n : ℕ) (i : Fin m) := E (n+i.val)
  obtain ⟨b,h⟩ := Finite.exists_infinite_fiber u
  refine ⟨b,fun H=>?_⟩
  obtain ⟨n,a,v⟩ := (Set.infinite_coe_iff.mp h).exists_gt H
  exact ⟨n,v,fun i=>congrFun (show u n=b from a) i⟩

theorem juntos (u : Respeta f) (h : Falla f A) :
    ∃ C E, C 0=A ∧ Cadena f C E ∧ ∀ m, ∃ b, Vuelve E m b := by
  obtain ⟨C,E,r,c⟩ := camino u h
  exact ⟨C,E,r,c,repite E⟩

end CodexBAvocetasBloquesDeReglasQueVuelven
#print axioms CodexBAvocetasBloquesDeReglasQueVuelven.camino
#print axioms CodexBAvocetasBloquesDeReglasQueVuelven.escala
#print axioms CodexBAvocetasBloquesDeReglasQueVuelven.repite
#print axioms CodexBAvocetasBloquesDeReglasQueVuelven.juntos
