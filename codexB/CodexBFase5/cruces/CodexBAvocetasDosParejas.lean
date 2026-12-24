import CodexBAvocetasOchoRestos

/- Codex B · R664 · Avocetas. Con prefijos 2,3 o 6,9 se reconoce toda visita a uno en la profundidad d, sin suponer que exista alguna. -/
namespace CodexBAvocetasDosParejas
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasOchoRestos (completo alterna)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasUltimos (rama)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def Senal (x d k : ℕ) :=
  iterar (d+4) (rama x d (2*3^k))=iterar (d+3) (rama x d (3*3^k))

def Reunion (x d k : ℕ) := Cita (d+4) (rama x d (2*3^k)) (rama x d (3*3^k))

variable {x d k : ℕ}

theorem salida (d p k x : ℕ) :
    iterar d (rama x d (p*3^k))=iterar d x+p*3^(peso d x+k) := by
  rw [rama,(alzar ..).1,pow_add]
  ring

theorem detector (a : 0<x) (d k : ℕ) :
    Senal x d k ↔ iterar d x=1 ∧ (peso d x+k)%2=0 := by
  rw [Senal,sumar,sumar,salida,salida,completo (positivo a _) (by positivity),alterna]
  omega

theorem dos (a : 0<x) (d : ℕ) :
    (Senal x d 0 ∨ Senal x d 1) ↔ iterar d x=1 := by
  rw [detector a,detector a]
  omega

theorem exclusiva (a : 0<x) (d : ℕ) : ¬(Senal x d 0 ∧ Senal x d 1) := by
  rw [detector a,detector a]
  omega

theorem reunion (g : Senal x d k) : Reunion x d k :=
  ⟨d+4,le_rfl,d+3,by omega,g⟩

theorem comienzo (a : 0<x) (d : ℕ) :
    CodexBLaPrimeraLlegadaTieneHorario.Primera x d ↔
    (Senal x d 0 ∨ Senal x d 1) ∧ ∀ i<d, ¬Senal x i 0 ∧ ¬Senal x i 1 := by
  unfold CodexBLaPrimeraLlegadaTieneHorario.Primera
  simp only [←not_or,dos a,ne_eq]

end CodexBAvocetasDosParejas
#print axioms CodexBAvocetasDosParejas.salida
#print axioms CodexBAvocetasDosParejas.detector
#print axioms CodexBAvocetasDosParejas.dos
#print axioms CodexBAvocetasDosParejas.exclusiva
#print axioms CodexBAvocetasDosParejas.reunion
#print axioms CodexBAvocetasDosParejas.comienzo
