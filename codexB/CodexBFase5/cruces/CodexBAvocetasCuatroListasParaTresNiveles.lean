import CodexBAvocetasBorrarLasParejasDeIndices

/- Codex B · R865 · Avocetas. Cada triple (k,v,i) pide las posiciones i+j·2^k·3^v, con 0≤j≤3. En el caso par basta una de tres listas. Las cuatro listas se verifican por reducción en el núcleo. -/
namespace CodexBAvocetasCuatroListasParaTresNiveles
open CodexBAvocetasDiferencias (Fila nula_iff)
variable {a b i j k v z D x w d y : ℕ} {f g : Fila}

open CodexBAvocetasBorrarLasParejasDeIndices (lee Pareja junta extremos)
open Salidas (T iterar)
open Reinicios (peso alzar)

abbrev Orden := ℕ × ℕ × ℕ

def salto (t : Orden) := 2^t.1*3^t.2.1
def fila (i s : ℕ) := [i,s+i,2*s+i,3*s+i]
def claves (l : List Orden) := l.flatMap (fun t=>fila t.2.2 (salto t))
def Cabe (D z : ℕ) (t : Orden) :=
  t.1≤4 ∧ t.2.2<salto t ∧ t.2.1+peso t.1 (D*t.2.2+z)≤2
def Util (D z : ℕ) (l : List Orden) := ∀ t∈l, Cabe D z t

instance (D z : ℕ) (t : Orden) : Decidable (Cabe D z t) := by unfold Cabe;infer_instance
instance (D z : ℕ) (l : List Orden) : Decidable (Util D z l) := by unfold Util;infer_instance

def impar : List Orden := [(1,0,0),(0,1,2),(2,0,0),(2,0,1),
  (1,1,0),(1,1,1),(0,2,0),(3,0,3)]

def primera : List Orden := [(0,0,0),(0,1,1),(0,1,2),(2,0,1),
  (2,0,2),(1,1,0),(1,1,1),(1,1,4),(3,0,0),(3,0,2),(0,2,0),(3,0,3),
  (2,1,0),(2,1,2),(1,2,0),(4,0,6)]

def segunda : List Orden := [(0,0,0),(0,1,1),(2,0,1),(1,1,0),(1,1,4),
  (1,1,5),(3,0,1),(3,0,2),(0,2,2),(3,0,5),(0,2,3),(0,2,5),(0,2,7),
  (2,1,8),(2,1,10),(1,2,8),(4,0,14)]

def tercera : List Orden := [(0,0,0),(0,1,2),(2,0,0),(2,0,1),(2,0,3),
  (1,1,1),(1,1,3),(1,1,4),(3,0,2),(0,2,1),(0,2,3),(2,1,4),(2,1,6),
  (1,2,4),(4,0,10)]

theorem cancela :
    Pareja (claves impar) 3 7 ∧ Pareja (claves primera) 2 6 ∧
    Pareja (claves segunda) 2 6 ∧ Pareja (claves tercera) 2 6 := by decide +kernel

set_option maxHeartbeats 8000000

def Eleccion (D z : ℕ) :=
  (z%2=1 → Util D z impar) ∧
  (z%2=0 → Util D z primera ∨ Util D z segunda ∨ Util D z tercera)

instance (D z : ℕ) : Decidable (Eleccion D z) := by unfold Eleccion;infer_instance

theorem restos : ∀ D<16, D%2≠1 ∨ ∀ z<16, Eleccion D z := by
  decide +kernel

end CodexBAvocetasCuatroListasParaTresNiveles
#print axioms CodexBAvocetasCuatroListasParaTresNiveles.cancela
#print axioms CodexBAvocetasCuatroListasParaTresNiveles.restos
