import CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos

/- Codex B · R1091 · Avocetas. Para cada plazo adicional t desde tres, a partir de la altura 3t+3 la última columna queda decidida por una tabla finita de fases. -/
namespace CodexBAvocetasElBordeVuelveEnUnMapaFinito
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der toca)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasLosImparesDelBorde (fila mas)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasUnRepresentantePorResiduo (representante reuniones)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
open CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos (vuelta vuelve reduce fase)

def extremo (d t : ℕ) := acierta (d+t) (numero 0 1 d (2^d-1))
def muestra (t e : ℕ) := 2^t*2^t+3^e%2^t
def tabla (t e : ℕ) := acierta t (fila (muestra t e))

theorem grande (t e : ℕ) : 3^t≤muestra t e := by
  unfold muestra
  apply le_trans _ (Nat.le_add_right ..)
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem muestra_mod (t e : ℕ) : muestra t e ≡ 3^e [MOD 2^t] := by
  have h : muestra t e ≡ 3^e%2^t [MOD 2^t] := Nat.ModEq.modulus_mul_add
  exact h.trans (by exact (Nat.mod_mod _ _))

theorem finito (A : 3≤t) (D : 3*t+3≤d) :
    extremo d t=true ↔ tabla t (d%vuelta t)=true := by
  unfold extremo tabla
  rw [borde A D]
  exact representante (Nat.pow_le_pow_right (by decide) (by omega)) (grande ..)
    ((reduce A d).trans (muestra_mod ..).symm)

theorem repite (A : 3≤t) (D : 3*t+3≤d) (E : 3*t+3≤e)
    (g : d ≡ e [MOD vuelta t]) : extremo d t=true ↔ extremo e t=true := by
  change d%vuelta t=e%vuelta t at g
  rw [finito A D,finito A E,g]

theorem siguiente (A : 3≤t) (D : 3*t+3≤d) :
    extremo d t=true ↔ extremo (d+vuelta t) t=true :=
  repite A D (by omega) (by exact (Nat.add_mod_right d (vuelta t)).symm)

end CodexBAvocetasElBordeVuelveEnUnMapaFinito
#print axioms CodexBAvocetasElBordeVuelveEnUnMapaFinito.grande
#print axioms CodexBAvocetasElBordeVuelveEnUnMapaFinito.muestra_mod
#print axioms CodexBAvocetasElBordeVuelveEnUnMapaFinito.finito
#print axioms CodexBAvocetasElBordeVuelveEnUnMapaFinito.repite
#print axioms CodexBAvocetasElBordeVuelveEnUnMapaFinito.siguiente
