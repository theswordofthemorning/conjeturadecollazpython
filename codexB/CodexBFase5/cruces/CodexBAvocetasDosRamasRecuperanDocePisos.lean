import CodexBAvocetasUnPeriodoEntreTresPisos

/- Codex B · R925 · Avocetas. El período D=3^w en los tres primeros pisos de la fila h equivale exactamente a una respuesta común en todos los positivos menores que 12D. Se incluye w=0. -/
namespace CodexBAvocetasDosRamasRecuperanDocePisos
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

theorem mismo (u : Respeta f) (t : Periodo (3^w) f) (p : 0<x) (c : x≤3*3^w) :
    h f x=h f (3^w) := by
  obtain ⟨y,v,a,b,e⟩ := sube u t p c (le_refl w)
  obtain ⟨z,l,r,g,s⟩ := reduce t v a
  have m := Nat.modEq_zero_iff_dvd.mp (g.symm.trans (Nat.modEq_zero_iff_dvd.mpr b))
  have h₀ := Nat.le_of_dvd l m
  rw [show z=3^w by omega] at s
  exact e.trans s

theorem filas (u : Respeta f) :
    Periodo (3^w) f ↔ Igual f (3*3^w) := by
  constructor
  · intro t x p c
    have b : 0<3^w := by positivity
    exact (mismo u t p c).trans ((mismo u t (by decide : 0<1) (by omega)).symm.trans
      (primera u))
  intro t x p c
  exact (t x p (by omega)).trans (t _ (by omega) (by omega)).symm

theorem doce (u : Respeta f) :
    Periodo (3^w) f ↔ ∀ x, 0<x → x<12*3^w → f x=f 1 := by
  rw [filas u]
  constructor
  · exact fun g _ p c=>intervalo u g p (by omega)
  exact fun g=>inversa u (fun x p c=>g x p (by omega))

def Cambio (w x : ℕ) (f : Fila) :=
  0<x ∧ x≤2*3^w ∧ h f x≠h f (x+3^w)

theorem cambio (f : Fila) (w : ℕ) : ¬Periodo (3^w) f ↔ ∃ x, Cambio w x f := by
  unfold Periodo Cambio
  push Not
  rfl

theorem propaga (u : Respeta f) (c : Cambio w x f) (p : w≤n) :
    ∃ y, Cambio n y f := by
  apply (cambio ..).mp
  intro t
  have h := (doce u).mp t
  have a : 3^w≤3^n := Nat.pow_le_pow_right (by decide) p
  exact (cambio f w).mpr ⟨x,c⟩ ((doce u).mpr fun x p v=>h x p (by omega))

end CodexBAvocetasDosRamasRecuperanDocePisos
#print axioms CodexBAvocetasDosRamasRecuperanDocePisos.mismo
#print axioms CodexBAvocetasDosRamasRecuperanDocePisos.filas
#print axioms CodexBAvocetasDosRamasRecuperanDocePisos.doce
#print axioms CodexBAvocetasDosRamasRecuperanDocePisos.cambio
#print axioms CodexBAvocetasDosRamasRecuperanDocePisos.propaga
