import CodexBAvocetasDosRamasRecuperanDocePisos

/- Codex B · R926 · Avocetas. Se toman los cuatro números 4r menos 1 más 4Dj. Se reúnen el primero con el segundo y el tercero con el cuarto. Con r entre 1 y 2D se comparan cuatro pisos con el siguiente. -/
namespace CodexBAvocetasDosComparacionesFijas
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

def pareja (D q r : ℕ) := toca q (4*r-1) (4*(r+D)-1)
def dos (D q r : ℕ) := pareja D q r && pareja D q (r+2*D)
def tablero (D q : ℕ) := (List.range (2*D)).all fun i=>dos D q (i+1)

theorem forma (p : 0<r) (D q : ℕ) :
    dos D q r=(toca q (4*r-1) (4*r-1+4*D) &&
      toca q (4*r-1+8*D) (4*r-1+12*D)) := by
  simp only [dos,pareja]
  rw [show 4*(r+D)-1=4*r-1+4*D by omega,show 4*(r+2*D)-1=4*r-1+8*D by omega,
    show 4*(r+2*D+D)-1=4*r-1+12*D by omega]

theorem dos_pisos (D q : ℕ) : tablero D q=true ↔ ∀ r, 0<r → r≤2*D → dos D q r=true := by
  simp only [tablero,List.all_eq_true,List.mem_range]
  constructor
  · intro g r p c
    simpa only [Nat.sub_add_cancel p] using g (r-1) (by omega)
  exact fun g i c=>g (i+1) (by omega) (by omega)

theorem cuatro_pisos (D q : ℕ) : tablero D q=true ↔
    ∀ r, 0<r → r≤4*D → Cita q (4*r-1) (4*(r+D)-1) := by
  simp only [dos_pisos,dos,pareja,Bool.and_eq_true,lectura]
  constructor
  · intro h r p c
    by_cases b : r≤2*D
    · exact (h r p b).1
    have t := (h (r-2*D) (by omega) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 2*D≤r)] at t
  exact fun h r p c=>⟨h r p (by omega),h _ (by omega) (by omega)⟩

theorem fuerza (u : Respeta f) (a : tablero D q=true)
    (p : 0<r) (c : r≤4*D) : h f r=h f (r+D) := by
  rw [←seis u p,←seis u (by omega : 0<r+D)]
  exact u (encuentro ((cuatro_pisos ..).mp a r p c))

end CodexBAvocetasDosComparacionesFijas
#print axioms CodexBAvocetasDosComparacionesFijas.forma
#print axioms CodexBAvocetasDosComparacionesFijas.dos_pisos
#print axioms CodexBAvocetasDosComparacionesFijas.cuatro_pisos
#print axioms CodexBAvocetasDosComparacionesFijas.fuerza
