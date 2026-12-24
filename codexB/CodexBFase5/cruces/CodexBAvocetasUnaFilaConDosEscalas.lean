import CodexBAvocetasLosRelojesConToleranciaTernaria

/- Codex B · R923 · Avocetas. La fila h(r) lee el bit de 6r menos 1, siempre unidad. Lee también el de 4r menos 1 y satisface h(2r)=h(3r). Que h sea constante hasta N basta para resolver los positivos menores que 4N. -/
namespace CodexBAvocetasUnaFilaConDosEscalas
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (clase)
open IgualdadIdentitaria (Collatz LlegaA1)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c x y z r n m i j k w D : ℕ} {f : Fila}

def h (f : Fila) (r : ℕ) := f (6*r-1)

def Igual (f : Fila) (N : ℕ) := ∀ r, 0<r → r≤N → h f r=f 1

theorem seis (u : Respeta f) (p : 0<r) : f (4*r-1)=h f r := by
  unfold h
  rw [impar u (by omega : (4*r-1)%2=1),show (3*(4*r-1)+1)/2=6*r-1 by omega]

theorem identidad (u : Respeta f) (p : 0<r) : h f (2*r)=h f (3*r) := by
  rw [←seis u (by omega : 0<3*r)]
  unfold h
  rw [show 6*(2*r)=4*(3*r) by omega]

theorem primera (u : Respeta f) : h f 1=f 1 := by
  change f 5=f 1
  rw [impar u (by decide : 5%2=1)]
  exact CodexBAvocetasReducirTodoElPeriodo.doble u 3 1

theorem intervalo (u : Respeta f) (g : Igual f n) (p : 0<x) (c : x<4*n) :
    f x=f 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases q : x=1
    · rw [q]
    by_cases l : x%2=0
    · exact (par u l).trans (ih _ (by omega) (by omega) (by omega))
    by_cases b : x%4=1
    · have a := (impar u (by omega : x%2=1)).trans
        (par u (by omega : ((3*x+1)/2)%2=0))
      exact a.trans (ih _ (by omega) (by omega) (by omega))
    let r := (x+1)/4
    have t : 0<r := by unfold r;omega
    exact (congrArg f (show x=4*r-1 by unfold r;omega)).trans
      ((seis u t).trans (g _ t (by unfold r;omega)))

theorem inversa (u : Respeta f) (g : ∀ x, 0<x → x<4*n → f x=f 1) : Igual f n := by
  intro r p c
  rw [←seis u p]
  exact g _ (by omega) (by omega)

end CodexBAvocetasUnaFilaConDosEscalas
#print axioms CodexBAvocetasUnaFilaConDosEscalas.seis
#print axioms CodexBAvocetasUnaFilaConDosEscalas.identidad
#print axioms CodexBAvocetasUnaFilaConDosEscalas.primera
#print axioms CodexBAvocetasUnaFilaConDosEscalas.intervalo
#print axioms CodexBAvocetasUnaFilaConDosEscalas.inversa
