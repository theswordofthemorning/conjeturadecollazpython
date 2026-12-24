import CodexBAvocetasSeisRestosYUnaVuelta

/- Codex B · R950 · Avocetas. Los seis restos impares que son unidades módulo 18 dan las seis leyes de los pasos impares. La séptima es el cierre de la vuelta binaria. -/
namespace CodexBAvocetasLasSeisEntradasImpares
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

def Siete (g : Fila) :=
  Primera g ∧ Segunda g ∧ Tercera g ∧
  (∀ k, g (16*k+1)=g (12*k+1)) ∧
  (∀ k, g (32*k+9)=g (3*k+1)) ∧
  (∀ k, g (64*k+25)=g (12*k+5)) ∧
  (∀ k, g (4*k+3)=g (12*k+9))

def Impares (g : Fila) := ∀ x, x%3≠0 → x%2=1 →
  g (indice x)=g (indice ((3*x+1)/2))

theorem caso1 (g : Fila) (k : ℕ) :
    g (indice (18*k+1))=g (indice ((3*(18*k+1)+1)/2)) ↔ g (16*k+1)=g (12*k+1) := by
  rw [show indice (18*k+1)=16*k+1 by unfold indice;split_ifs <;> omega,
    show indice ((3*(18*k+1)+1)/2)=12*k+1 by unfold indice;split_ifs <;> omega]

theorem caso5 (g : Fila) (k : ℕ) :
    g (indice (18*k+5))=g (indice ((3*(18*k+5)+1)/2)) ↔ g (32*k+9)=g (3*k+1) := by
  rw [show indice (18*k+5)=32*k+9 by unfold indice;split_ifs <;> omega,
    show indice ((3*(18*k+5)+1)/2)=3*k+1 by unfold indice;split_ifs <;> omega]

theorem caso7 (g : Fila) (k : ℕ) :
    g (indice (18*k+7))=g (indice ((3*(18*k+7)+1)/2)) ↔ g (64*k+25)=g (12*k+5) := by
  rw [show indice (18*k+7)=64*k+25 by unfold indice;split_ifs <;> omega,
    show indice ((3*(18*k+7)+1)/2)=12*k+5 by unfold indice;split_ifs <;> omega]

theorem caso11 (g : Fila) (k : ℕ) :
    g (indice (18*k+11))=g (indice ((3*(18*k+11)+1)/2)) ↔ g (8*k+5)=g (3*k+2) := by
  rw [show indice (18*k+11)=8*k+5 by unfold indice;split_ifs <;> omega,
    show indice ((3*(18*k+11)+1)/2)=3*k+2 by unfold indice;split_ifs <;> omega]

theorem caso13 (g : Fila) (k : ℕ) :
    g (indice (18*k+13))=g (indice ((3*(18*k+13)+1)/2)) ↔ g (4*k+3)=g (12*k+9) := by
  rw [show indice (18*k+13)=4*k+3 by unfold indice;split_ifs <;> omega,
    show indice ((3*(18*k+13)+1)/2)=12*k+9 by unfold indice;split_ifs <;> omega]

theorem caso17 (g : Fila) (k : ℕ) :
    g (indice (18*k+17))=g (indice ((3*(18*k+17)+1)/2)) ↔ g (2*k+2)=g (3*k+3) := by
  rw [show indice (18*k+17)=2*k+2 by unfold indice;split_ifs <;> omega,
    show indice ((3*(18*k+17)+1)/2)=3*k+3 by unfold indice;split_ifs <;> omega]

theorem necesita (u : Respeta f) : Impares (h f) := by
  intro x p c
  rw [lee u p,lee u (by omega : ((3*x+1)/2)%3≠0)]
  exact impar u c

theorem todas (u : Respeta f) : Siete (h f) := by
  have z := necesita u
  refine ⟨(reales u).1,(reales u).2,tercera u,?_,?_,?_,?_⟩
  · exact fun k=>(caso1 _ k).mp (z _ (by omega) (by omega))
  · exact fun k=>(caso5 _ k).mp (z _ (by omega) (by omega))
  · exact fun k=>(caso7 _ k).mp (z _ (by omega) (by omega))
  exact fun k=>(caso13 _ k).mp (z _ (by omega) (by omega))

end CodexBAvocetasLasSeisEntradasImpares
#print axioms CodexBAvocetasLasSeisEntradasImpares.caso1
#print axioms CodexBAvocetasLasSeisEntradasImpares.caso5
#print axioms CodexBAvocetasLasSeisEntradasImpares.caso7
#print axioms CodexBAvocetasLasSeisEntradasImpares.caso11
#print axioms CodexBAvocetasLasSeisEntradasImpares.caso13
#print axioms CodexBAvocetasLasSeisEntradasImpares.caso17
#print axioms CodexBAvocetasLasSeisEntradasImpares.necesita
#print axioms CodexBAvocetasLasSeisEntradasImpares.todas
