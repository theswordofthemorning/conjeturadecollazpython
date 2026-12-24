import CodexBAvocetasElAmarreHastaVeinteVecesD

/- Codex B · R928 · Avocetas. La diferencia binaria entre los índices x y x+D se descompone exactamente en dos o tres diferencias a distancia 3D. Sólo usa h(2r)=h(3r). -/
namespace CodexBAvocetasDosHijasOTresSinSaltarAltura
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

open CodexBAvocetasUnaFilaConDosEscalas (h Igual seis identidad primera intervalo inversa)

open CodexBAvocetasUnPeriodoEntreTresPisos (Periodo reduce al_par sube)

open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasElAmarreHastaVeinteVecesD (Todo)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasDecision (encuentro)
variable {q : ℕ}

def delta (D x : ℕ) (f : Fila) := h f x ^^ h f (x+D)

theorem lee (D x : ℕ) (f : Fila) :
    delta D x f=true ↔ h f x≠h f (x+D) := by
  unfold delta
  cases h f x <;> cases h f (x+D) <;> decide

theorem par_vez (u : Respeta f) (p : 0<x) (e : x%2=0) :
    h f x=h f (3*(x/2)) := by
  have a := identidad u (by omega : 0<x/2)
  rwa [show 2*(x/2)=x by omega] at a

theorem tres (u : Respeta f) (p : 0<x) (e : x%2=0) (D : ℕ) :
    delta D x f=(delta (3*D) (x+D) f ^^ delta (3*D) (3*(x/2)) f ^^
      delta (3*D) (3*(x/2)+3*D) f) := by
  have a := par_vez u (by omega : 0<x+4*D) (by omega)
  rw [show 3*((x+4*D)/2)=3*(x/2)+3*D+3*D by omega] at a
  unfold delta
  rw [show x+D+3*D=x+4*D by omega,a,par_vez u p e]
  generalize h f (x+D)=b, h f (3*(x/2))=c, h f (3*(x/2)+3*D)=d,
    h f (3*(x/2)+3*D+3*D)=g
  cases b <;> cases c <;> cases d <;> cases g <;> decide

theorem dos (u : Respeta f) (p : x%2=1) (o : D%2=1) :
    delta D x f=(delta (3*D) x f ^^ delta (3*D) (3*((x+D)/2)) f) := by
  have a := par_vez u (by omega : 0<x+3*D) (by omega)
  rw [show 3*((x+3*D)/2)=3*((x+D)/2)+3*D by omega] at a
  unfold delta
  rw [a,par_vez u (by omega : 0<x+D) (by omega)]
  generalize h f x=b, h f (3*((x+D)/2))=c, h f (3*((x+D)/2)+3*D)=d
  cases b <;> cases c <;> cases d <;> decide

end CodexBAvocetasDosHijasOTresSinSaltarAltura
#print axioms CodexBAvocetasDosHijasOTresSinSaltarAltura.lee
#print axioms CodexBAvocetasDosHijasOTresSinSaltarAltura.par_vez
#print axioms CodexBAvocetasDosHijasOTresSinSaltarAltura.tres
#print axioms CodexBAvocetasDosHijasOTresSinSaltarAltura.dos
