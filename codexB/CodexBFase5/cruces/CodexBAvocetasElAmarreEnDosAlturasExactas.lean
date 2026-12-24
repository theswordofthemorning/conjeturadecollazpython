import CodexBAvocetasUnaFechaParaUnaVentanaFinita

/- Codex B · R887 · Avocetas. Comprobar los dos niveles a algún plazo equivale exactamente a resolver las unidades que abarcan. Un solo éxito alcanza también a todo positivo hasta 24 por 3^w. -/
namespace CodexBAvocetasElAmarreEnDosAlturasExactas
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila nula_iff)
open CodexBAvocetasBorrarLasParejasDeIndices (lee)
open CodexBAvocetasCuatroListasParaTresNiveles (fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
open CodexBAvocetasHastaElDobleDelNivel (Piso Fase)
open CodexBAvocetasTransportarHastaLosDosSiguientes (Dos)
open CodexBAvocetasDosNivelesRecuperanElAnterior (dos)
open CodexBAvocetasTresNivelesYTodoElIntervalo (todos)
open CodexBAvocetasPreguntas (marca si conserva)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura encuentro)
open CodexBPendientesImpares (Cita)
open CodexBIdentidad (shortcut)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {n x y D w q j k : ℕ} {f : Fila}

open CodexBAvocetasElTableroTernarioConRelojes (ramas nivel tablero lee_nivel paridad intervalo)
open Salidas (sumar)
variable {N r : ℕ}

open CodexBAvocetasUnaFechaParaUnaVentanaFinita (Resuelta clase marcas reloj parejas)

theorem equivalencia (c : 0<w) : (∃ q, tablero w q=true) ↔ Resuelta (36*3^w) := by
  constructor
  · rintro ⟨q,b⟩
    exact (marcas _).mp (intervalo (conserva 1) c b)
  intro h
  obtain ⟨q,t⟩ := reloj h
  refine ⟨2*q,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact parejas t (dvd_pow_self _ (by omega : w+1≠0)) (by rw [pow_add];omega)
  exact parejas t (dvd_pow_self _ (by omega : w+2≠0)) (by rw [pow_add];omega)

theorem hasta (c : 0<w) (h : tablero w q=true) (p : 0<x) (b : x≤24*3^w) :
    LlegaA1 x :=
  (clase x).mp (todos (conserva 1) (intervalo (conserva 1) c h) p b)

theorem criterio : Collatz ↔ ∀ H, ∃ w≥H, ∃ q, tablero w q=true := by
  constructor
  · intro g H
    exact ⟨H+1,by omega,(equivalencia (by omega : 0<H+1)).mpr (fun x p _=>g x (by omega))⟩
  intro t x p
  obtain ⟨w,c,q,h⟩ := t x
  have a := Nat.lt_pow_self (by decide : 1<3) (n:=w)
  exact hasta (by omega) h p (by omega)

end CodexBAvocetasElAmarreEnDosAlturasExactas
#print axioms CodexBAvocetasElAmarreEnDosAlturasExactas.equivalencia
#print axioms CodexBAvocetasElAmarreEnDosAlturasExactas.hasta
#print axioms CodexBAvocetasElAmarreEnDosAlturasExactas.criterio
