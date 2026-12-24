import CodexBAvocetasRestaurarCadaPaso

/- Codex B · R952 · Avocetas. Una fila arbitraria se obtiene de una respuesta invariante si y sólo si satisface las siete familias. Se recupera también el valor auxiliar en cero. -/
namespace CodexBAvocetasSieteLeyesExactas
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
open CodexBAvocetasRestaurarCadaPaso (paso_unidad extiende unidad)
theorem paso (s : Siete g) (x : ℕ) : extiende g x=extiende g (T x) := by
  by_cases z : x=0
  · rw [z,show T 0=0 by rw [T];rfl]
  by_cases p : x%3≠0
  · rw [unidad g p,unidad g (by rw [T];split <;> omega : T x%3≠0)]
    exact paso_unidad s p
  rw [extiende,ite_eq_right z,ite_eq_right p,T]
  split
  · rfl
  exact (unidad g (by omega : ((3*x+1)/2)%3≠0)).symm

theorem camino (s : Siete g) (x k : ℕ) : extiende g (iterar k x)=extiende g x := by
  induction k generalizing x with
  | zero => rw [iterar]
  | succ k ih => rw [iterar,ih,←paso s x]

theorem respeta (s : Siete g) : Respeta (extiende g) := by
  intro x y a
  obtain ⟨i,j,b⟩ := (shortcut ..).mp a
  exact (camino s x i).symm.trans ((congrArg (extiende g) b).trans (camino s y j))

theorem recupera (s : Siete g) : h (extiende g)=g := by
  funext r
  by_cases z : r=0
  · rw [z]
    change extiende g 0=g 0
    rw [extiende,ite_eq_left rfl]
  have v : 0<r := by omega
  rw [salida (respeta s) v,unidad g (by omega : (9*r-1)%3≠0),uno v]

theorem exactas (g : Fila) : Siete g ↔ ∃ f, Respeta f ∧ h f=g := by
  constructor
  · exact fun s=>⟨extiende g,respeta s,recupera s⟩
  rintro ⟨f,u,rfl⟩
  exact todas u

end CodexBAvocetasSieteLeyesExactas
#print axioms CodexBAvocetasSieteLeyesExactas.paso
#print axioms CodexBAvocetasSieteLeyesExactas.camino
#print axioms CodexBAvocetasSieteLeyesExactas.respeta
#print axioms CodexBAvocetasSieteLeyesExactas.recupera
#print axioms CodexBAvocetasSieteLeyesExactas.exactas
