import CodexBAvocetasLasSeisEntradasImpares

/- Codex B · R951 · Avocetas. Las siete leyes restauran los pasos impares y pares sobre las unidades. Los demás positivos se leen sobre la primera unidad de su trayectoria. -/
namespace CodexBAvocetasRestaurarCadaPaso
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasUnaFilaConDosEscalas (h identidad primera intervalo)
open CodexBAvocetasUnaSegundaLeyDeLaFila (Primera Segunda reales)
open CodexBAvocetasUnaExcepcionFijaDePrueba (Tercera salida tercera)
open IgualdadIdentitaria (Collatz LlegaA1 Identicos)
open CodexBIdentidad (shortcut)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {x y z a b n m r k t : ℕ} {f g : Fila}

open CodexBAvocetasSeisRestosYUnaVuelta (indice codigo lee duplica)

open CodexBAvocetasSeisRestosYUnaVuelta (uno)
open CodexBAvocetasLasSeisEntradasImpares (Siete Impares caso1 caso5 caso7 caso11 caso13 caso17 todas)
theorem restaura (s : Siete g) : Impares g := by
  obtain ⟨p,q,_,b,c,d,e⟩ := s
  intro x v l
  let k := x/18
  rcases (show x=18*k+1 ∨ x=18*k+5 ∨ x=18*k+7 ∨ x=18*k+11 ∨
    x=18*k+13 ∨ x=18*k+17 by unfold k;omega) with a|a|a|a|a|a
  · rw [a]
    exact (caso1 g k).mpr (b k)
  · rw [a]
    exact (caso5 g k).mpr (c k)
  · rw [a]
    exact (caso7 g k).mpr (d k)
  · rw [a]
    exact (caso11 g k).mpr (q k)
  · rw [a]
    exact (caso13 g k).mpr (e k)
  rw [a]
  apply (caso17 g k).mpr
  rw [show 2*k+2=2*(k+1) by omega,show 3*k+3=3*(k+1) by omega]
  exact p _ (by omega)

theorem paso_unidad (s : Siete g) (v : x%3≠0) : g (indice x)=g (indice (T x)) := by
  rw [T]
  split
  · have a := duplica s.2.2.1 (x:=x/2) (by omega)
    rwa [show 2*(x/2)=x by omega] at a
  exact restaura s x v (by omega)

def extiende (g : Fila) (x : ℕ) : Bool :=
  if x=0 then g 0 else if x%3≠0 then g (indice x) else
  if x%2=0 then extiende g (x/2) else g (indice ((3*x+1)/2))
termination_by x
decreasing_by omega

theorem unidad (g : Fila) (v : x%3≠0) : extiende g x=g (indice x) := by
  rw [extiende,ite_eq_right (by omega),ite_eq_left v]

end CodexBAvocetasRestaurarCadaPaso
#print axioms CodexBAvocetasRestaurarCadaPaso.restaura
#print axioms CodexBAvocetasRestaurarCadaPaso.paso_unidad
#print axioms CodexBAvocetasRestaurarCadaPaso.unidad
