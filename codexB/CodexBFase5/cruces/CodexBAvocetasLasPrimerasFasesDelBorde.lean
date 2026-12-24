import CodexBAvocetasElBordeVuelveEnUnMapaFinito

/- Codex B · R1092 · Avocetas. Con siete pasos después del corte ninguna fase sirve. Con ocho sirve una de 64, con nueve tres de 128. -/
namespace CodexBAvocetasLasPrimerasFasesDelBorde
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
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (tabla extremo muestra finito repite siguiente)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def control (t : ℕ) (f : ℕ → Bool) :=
  (List.range (vuelta t)).all fun e=>decide (tabla t e=f e)

theorem usa (f : ℕ → Bool) (h : control t f=true) (A : 3≤t) (D : 3*t+3≤d) :
    extremo d t=true ↔ f (d%vuelta t)=true := by
  have v : ∀e<vuelta t, tabla t e=f e := by
    simpa only [control,List.all_eq_true,List.mem_range,decide_eq_true_eq] using h
  rw [finito A D,v _ (Nat.mod_lt _ (by unfold vuelta;positivity))]

theorem siete (D : 24≤d) : extremo d 7≠true := by
  have v := usa (t:=7) (fun _=>false) (by decide +kernel) (by decide) D
  exact fun e=>Bool.false_ne_true (v.mp e)

theorem ocho (D : 27≤d) : extremo d 8=true ↔ d%64=30 :=
  (usa (t:=8) (fun e=>decide (e=30)) (by decide +kernel) (by decide) D).trans
    (by simp only [decide_eq_true_eq];rfl)

theorem nueve (D : 30≤d) :
    extremo d 9=true ↔ d%128=30 ∨ d%128=78 ∨ d%128=94 :=
  (usa (t:=9) (fun e=>decide (e=30 ∨ e=78 ∨ e=94))
    (by decide +kernel) (by decide) D).trans (by simp only [decide_eq_true_eq];rfl)

end CodexBAvocetasLasPrimerasFasesDelBorde
#print axioms CodexBAvocetasLasPrimerasFasesDelBorde.usa
#print axioms CodexBAvocetasLasPrimerasFasesDelBorde.siete
#print axioms CodexBAvocetasLasPrimerasFasesDelBorde.ocho
#print axioms CodexBAvocetasLasPrimerasFasesDelBorde.nueve
