import CodexBAvocetasLaSegundaLeyDetectaLaAlternancia

/- Codex B · R949 · Avocetas. Toda unidad x admite un índice r con 9r menos 1 igual a 2^k por x para un k de cero a cinco. Al duplicar x se repite r o se pasa a 64r menos 7. -/
namespace CodexBAvocetasSeisRestosYUnaVuelta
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

def indice (x : ℕ) :=
  if x%9=1 then (8*x+1)/9 else
  if x%9=2 then (4*x+1)/9 else
  if x%9=4 then (2*x+1)/9 else
  if x%9=5 then (16*x+1)/9 else
  if x%9=7 then (32*x+1)/9 else (x+1)/9

theorem codigo (p : x%3≠0) : 0 < indice x ∧ ∃ k≤5, 9*indice x-1=2^k*x := by
  unfold indice
  split_ifs
  · exact ⟨by omega,3,by omega,by omega⟩
  · exact ⟨by omega,2,by omega,by omega⟩
  · exact ⟨by omega,1,by omega,by omega⟩
  · exact ⟨by omega,4,by omega,by omega⟩
  · exact ⟨by omega,5,by omega,by omega⟩
  exact ⟨by omega,0,by omega,by omega⟩

theorem uno (p : 0<r) : indice (9*r-1)=r := by
  unfold indice
  split_ifs <;> omega

theorem vuelta (p : x%3≠0) : indice (2*x)=indice x ∨ indice (2*x)=64*indice x-7 := by
  unfold indice
  split_ifs <;> omega

theorem lee (u : Respeta f) (p : x%3≠0) : h f (indice x)=f x := by
  obtain ⟨v,k,_,l⟩ := codigo p
  rw [salida u v,l,doble u]

theorem duplica (a : Tercera g) (p : x%3≠0) : g (indice (2*x))=g (indice x) := by
  rcases vuelta p with e|e
  · rw [e]
  rw [e]
  exact a _ (codigo p).1

end CodexBAvocetasSeisRestosYUnaVuelta
#print axioms CodexBAvocetasSeisRestosYUnaVuelta.codigo
#print axioms CodexBAvocetasSeisRestosYUnaVuelta.uno
#print axioms CodexBAvocetasSeisRestosYUnaVuelta.vuelta
#print axioms CodexBAvocetasSeisRestosYUnaVuelta.lee
#print axioms CodexBAvocetasSeisRestosYUnaVuelta.duplica
