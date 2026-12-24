import CodexBAvocetasCincoReglasParaSeguirUnFallo

/- Codex B · R930 · Avocetas. Cada fallo de Collatz daría cambios de la marca de 1 enlazados en todas las alturas desde una inicial. Ningún plazo reúne ni siquiera las dos ramas responsables del cambio. -/
namespace CodexBAvocetasUnaCadenaEnCadaAltura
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

open CodexBAvocetasDosHijasOTresSinSaltarAltura (delta lee dos tres)
variable {e : Fin 5}
open CodexBAvocetasDosRamasRecuperanDocePisos (Cambio cambio propaga doce filas)

open CodexBAvocetasCincoReglasParaSeguirUnFallo (Legal mueve sigue)
variable {X : ℕ → ℕ} {E : ℕ → Fin 5}

def Cadena (w : ℕ) (f : Fila) (X : ℕ → ℕ) (E : ℕ → Fin 5) :=
  (∀ n, Cambio (w+n) (X n) f) ∧
  ∀ n, Legal (X n) (E n) ∧ X (n+1)=mueve (3^(w+n)) (X n) (E n)

theorem camino (u : Respeta f) (a : Cambio w x f) :
    ∃ X E, X 0=x ∧ Cadena w f X E := by
  let S := {p : ℕ × ℕ // Cambio p.1 p.2 f}
  have g (p : S) : ∃ e : Fin 5, Legal p.val.2 e ∧
      Cambio (p.val.1+1) (mueve (3^p.val.1) p.val.2 e) f := sigue u p.property
  choose L r b using g
  let F (p : S) : S := ⟨(p.val.1+1,mueve (3^p.val.1) p.val.2 (L p)),b p⟩
  let Y (n : ℕ) := F^[n] (⟨(w,x),a⟩ : S)
  have paso (n : ℕ) : Y (n+1)=F (Y n) := Function.iterate_succ_apply' ..
  have al (n : ℕ) : (Y n).val.1=w+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [paso];change (Y n).val.1+1=w+(n+1);omega
  refine ⟨fun n=>(Y n).val.2,fun n=>L (Y n),rfl,?_,?_⟩
  · intro n
    rw [←al n]
    exact (Y n).property
  intro n
  dsimp only
  rw [paso,←al n]
  exact ⟨r _,rfl⟩

theorem existe (g : ¬Collatz) : ∃ w x, Cambio w x (marca 1) := by
  by_contra! t
  apply g
  intro x p
  have s : Periodo (3^x) (marca 1) := by_contra fun h=>by
    obtain ⟨z,a⟩ := (cambio ..).mp h
    exact t x z a
  have c := Nat.lt_pow_self (by decide : 1<3) (n:=x)
  exact (clase _).mp ((doce (conserva 1)).mp s _ p (by omega))

theorem excluye (u : Respeta f) (a : Cambio w x f) (q : ℕ) :
    ¬Cita q (4*x-1) (4*(x+3^w)-1) := by
  intro t
  obtain ⟨p,_,r⟩ := a
  apply r
  rw [←seis u p,←seis u (by omega : 0<x+3^w)]
  exact u (encuentro t)

theorem nunca (g : Collatz) (a : Cambio w x (marca 1)) : False := by
  apply (cambio ..).mpr ⟨x,a⟩
  exact (doce (conserva 1)).mpr fun i p _=>(clase i).mpr (g i p)

theorem criterio : ¬Collatz ↔ ∃ w X E, Cadena w (marca 1) X E ∧
    ∀ n q, ¬Cita q (4*X n-1) (4*(X n+3^(w+n))-1) := by
  constructor
  · intro g
    obtain ⟨w,x,t⟩ := existe g
    obtain ⟨X,E,_,a⟩ := camino (conserva 1) t
    exact ⟨w,X,E,a,fun n=>excluye (conserva 1) (a.1 n)⟩
  rintro ⟨_,_,_,a,_⟩ g
  exact nunca g (a.1 0)

end CodexBAvocetasUnaCadenaEnCadaAltura
#print axioms CodexBAvocetasUnaCadenaEnCadaAltura.camino
#print axioms CodexBAvocetasUnaCadenaEnCadaAltura.existe
#print axioms CodexBAvocetasUnaCadenaEnCadaAltura.excluye
#print axioms CodexBAvocetasUnaCadenaEnCadaAltura.nunca
#print axioms CodexBAvocetasUnaCadenaEnCadaAltura.criterio
