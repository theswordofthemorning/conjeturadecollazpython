import CodexBAvocetasDosNivelesRecuperanElAnterior

/- Codex B · R881 · Avocetas. La paridad de una columna de paso D es la suma módulo dos de una lista explícita de paridades. Se conservan multiplicidades. La identidad vale también si la respuesta inicial es impar. -/
namespace CodexBAvocetasLaReglaExactaDeUnaColumna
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

def nivel (w z : ℕ) (t : Orden) := peso t.1 (3^w*t.2.2+z)+(t.2.1+w)
def sitio (w z : ℕ) (t : Orden) := iterar t.1 (3^w*t.2.2+z)
def valor (f : Fila) (w z : ℕ) (t : Orden) := cuatro f (3^nivel w z t) (sitio w z t)

def suma (f : Fila) (w z : ℕ) : List Orden → Bool
  | [] => false
  | t::l => valor f w z t ^^ suma f w z l

theorem orden (u : Respeta f) (w z : ℕ) (t : Orden) :
    lee (posiciones f (3^w) z) (fila t.2.2 (salto t))=valor f w z t := by
  obtain ⟨k,v,i⟩ := t
  rw [cambio]
  change cuatro f ((2^k*3^v)*3^w) (3^w*i+z)=_
  rw [mul_assoc,←pow_add,lleva u
    (show Trazo k (peso k (3^w*i+z)) (3^w*i+z) (iterar k (3^w*i+z)) from ⟨rfl,rfl⟩),←pow_add]
  rfl

theorem lista (u : Respeta f) (w z : ℕ) (l : List Orden) :
    lee (posiciones f (3^w) z) (claves l)=suma f w z l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [claves,List.flatMap_cons,junta,orden u,suma]
    exact congrArg (fun b=>valor f w z t ^^ b) ih

theorem identidad (u : Respeta f) (a : r<8) (e : 3^w*r+z=8*x) (p : l∈banco r) :
    cuatro f (3^w) x=suma f w z l := by
  have g := conserva (posiciones f (3^w) z) (claves l++fila r 8)
  rw [CodexBAvocetasVeinticuatroListasHaciaAtras.todas r a l p,junta,lista u,cambio,e,ocho u] at g
  exact ((nula_iff ..).mp g.symm).symm

theorem activa (h : suma f w z l=true) : ∃ t∈l, valor f w z t=true := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    by_cases a : valor f w z t=true
    · exact ⟨t,by simp,a⟩
    rw [suma,Bool.eq_false_iff.mpr a,Bool.false_xor] at h
    obtain ⟨v,p,g⟩ := ih h
    exact ⟨v,by simp [p],g⟩

end CodexBAvocetasLaReglaExactaDeUnaColumna
#print axioms CodexBAvocetasLaReglaExactaDeUnaColumna.orden
#print axioms CodexBAvocetasLaReglaExactaDeUnaColumna.lista
#print axioms CodexBAvocetasLaReglaExactaDeUnaColumna.identidad
#print axioms CodexBAvocetasLaReglaExactaDeUnaColumna.activa
