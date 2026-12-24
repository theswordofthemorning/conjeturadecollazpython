import CodexBAvocetasHastaElDobleDelNivel

/- Codex B · R872 · Avocetas. Si se conoce el primer cuarto y la paridad, cada impar de la tercera rama tiene el mismo bit que la mitad del punto contiguo de la cuarta rama. -/
namespace CodexBAvocetasLaParejaDeLasDosRamasAltas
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

theorem pareja (u : Respeta f) (h : Fase D f) (l : Piso D f)
    (e : 3∣D) (o : D%2=1) (p : x%3≠0) (c : x%2=1) (a : 2*D≤x) (t : x<3*D) :
    f x=f ((x+D)/2) := by
  let z := x-2*D
  have b : x=2*D+z := by unfold z;omega
  have v : z%3≠0 := by omega
  have g := despliega h v (by omega)
  rw [l z v (by omega),mitad u l (x:=D+z) (by omega) (by omega) (by omega),
    Bool.xor_self,Bool.false_xor,←b,show 3*D+z=x+D by omega,par u (by omega : (x+D)%2=0)] at g
  exact (nula_iff ..).mp g

theorem cima (u : Respeta f) (h : Fase D f) (l : Piso (2*D) f)
    (e : 3∣D) (o : D%2=1) (p : x%3≠0) (c : x%2=1) (a : 3*D≤x) (t : x<4*D) :
    f x=f 1 := by
  let z := x-3*D
  have b : x=3*D+z := by unfold z;omega
  have v : z%3≠0 := by omega
  have g := despliega h v (by omega)
  rw [l z v (by omega),l (D+z) (by omega) (by omega),
      mitad u l (x:=2*D+z) (by omega) (by omega) (by omega),
      Bool.xor_self,Bool.false_xor,←b] at g
  exact ((nula_iff ..).mp g).symm

theorem cuatro_pisos (u : Respeta f) (h : Fase D f) (l : Piso (2*D) f)
    (e : 3∣D) (o : D%2=1) : Piso (4*D) f := by
  intro x p t
  by_cases c : x%2=0
  · exact mitad u l p c (by omega)
  by_cases a : x<2*D
  · exact l x p a
  by_cases z : x<3*D
  · exact (pareja u h (menor l (by omega)) e o p (by omega) (by omega) z).trans
      (l _ (by omega) (by omega))
  exact cima u h l e o p (by omega) (by omega) t

end CodexBAvocetasLaParejaDeLasDosRamasAltas
#print axioms CodexBAvocetasLaParejaDeLasDosRamasAltas.pareja
#print axioms CodexBAvocetasLaParejaDeLasDosRamasAltas.cima
#print axioms CodexBAvocetasLaParejaDeLasDosRamasAltas.cuatro_pisos
