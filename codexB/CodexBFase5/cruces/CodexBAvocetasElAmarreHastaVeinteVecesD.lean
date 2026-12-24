import CodexBAvocetasDosComparacionesFijas

/- Codex B · R927 · Avocetas. Las dos citas de R926 para todo r y algún plazo común equivalen exactamente a la llegada de todos los positivos menores que 20D. Sólo se necesitan 2D columnas con las parejas fijadas de antemano. -/
namespace CodexBAvocetasElAmarreHastaVeinteVecesD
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

open CodexBAvocetasDosRamasRecuperanDocePisos (mismo filas doce Cambio cambio propaga)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCertificado (toca lectura)
open CodexBAvocetasDecision (encuentro)
open CodexBAvocetasCopias (amplia)
open CodexBIdentidad (shortcut)
open IgualdadIdentitaria (llega_a_1_iff)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (combina)
variable {q N : ℕ}

open CodexBAvocetasDosComparacionesFijas (pareja dos tablero forma dos_pisos cuatro_pisos fuerza)

def Todo (N : ℕ) := ∀ x, 0<x → x<N → LlegaA1 x

theorem reloj (g : Todo N) : ∃ q, ∀ x, 0<x → x<N → Cita q x 1 := by
  induction N with
  | zero => exact ⟨0,fun _ _ c=>by omega⟩
  | succ n ih =>
    obtain ⟨q,h⟩ := ih (fun x p c=>g x p (by omega))
    by_cases b : n=0
    · exact ⟨0,fun _ _ c=>by omega⟩
    obtain ⟨i,j,t⟩ := (shortcut ..).mp ((llega_a_1_iff _).mp (g n (by omega) (by omega)))
    refine ⟨q+i+j,fun x p c=>?_⟩
    rcases Nat.eq_or_lt_of_le (show x≤n by omega) with v|v
    · subst x
      exact ⟨i,by omega,j,by omega,t⟩
    exact amplia (h x p v) (by omega)

theorem cinco (u : Respeta f) (a : tablero (3^w) q=true) : Igual f (5*3^w) := by
  have p : Periodo (3^w) f := fun r t c=>fuerza u a t (by omega)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro t c
    by_cases v : r≤3*3^w
    · exact (filas u).mp p r t v
    have b : 0<3^w := by positivity
    have e := fuerza u a (by omega : 0<r-3^w) (by omega)
    rw [Nat.sub_add_cancel (by omega : 3^w≤r)] at e
    exact e.symm.trans (ih _ (by omega) (by omega) (by omega))

theorem veinte (w : ℕ) :
    (∃ q, tablero (3^w) q=true) ↔ Todo (20*3^w) := by
  constructor
  · rintro ⟨q,a⟩ x p c
    exact (clase x).mp (intervalo (conserva 1) (cinco (conserva 1) a) p (by omega))
  intro g
  obtain ⟨q,t⟩ := reloj g
  refine ⟨2*q,(cuatro_pisos ..).mpr ?_⟩
  intro r p c
  exact combina (t _ (by omega) (by omega)) (t _ (by omega) (by omega))

theorem criterio : Collatz ↔ ∀ H, ∃ w≥H, ∃ q, tablero (3^w) q=true := by
  constructor
  · exact fun g H=>⟨H,le_rfl,(veinte _).mpr (fun x p _=>g x p)⟩
  intro h x p
  obtain ⟨w,c,q,t⟩ := h x
  have r := Nat.lt_pow_self (by decide : 1<3) (n:=w)
  exact (veinte w).mp ⟨q,t⟩ x p (by omega)

end CodexBAvocetasElAmarreHastaVeinteVecesD
#print axioms CodexBAvocetasElAmarreHastaVeinteVecesD.reloj
#print axioms CodexBAvocetasElAmarreHastaVeinteVecesD.cinco
#print axioms CodexBAvocetasElAmarreHastaVeinteVecesD.veinte
#print axioms CodexBAvocetasElAmarreHastaVeinteVecesD.criterio
