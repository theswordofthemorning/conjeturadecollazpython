import CodexBAvocetasOchoPasosYPesoSinCota

/- Codex B · R1095 · Avocetas. Al primer plazo de ocho o de nueve el único reparto es 02 con 13. Se dan cuatro fechas que sirven en todas las alturas de cada fase. -/
namespace CodexBAvocetasLosRelojesDeLasDosFases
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
open CodexBAvocetasLasPrimerasFasesDelBorde (siete ocho nueve)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasDesdeLaTerceraAltura (masTiempo siete_desde ocho_desde nueve_desde)
open CodexBAvocetasOchoPasosYPesoSinCota (Primero primer_ocho primer_nueve maximo)
open CodexBAvocetasUnRepresentantePorResiduo (compara)
open CodexBAvocetasNoVolverAlTramoImpar (cita)
open CodexBAvocetasLosImparesDelBorde (final)
open CodexBPendientesImpares (Cita)
open Salidas (sumar)

def test (t m : ℕ) :=
  decide (iterar t (fila m 0)=iterar t (fila m 2) ∧ iterar 3 (fila m 1)=iterar 4 (fila m 3)) &&
  !toca t (fila m 0) (fila m 1) && !toca t (fila m 0) (fila m 3)

def Relojes (d t : ℕ) :=
  let f := numero 0 1 d (2^d-1)
  iterar (d+t) (f 0)=iterar (d+t) (f 2) ∧ iterar (d+3) (f 1)=iterar (d+4) (f 3) ∧
    ∀k<3, Juntas k (d+t) f → k=1

theorem transporta (g : 4≤t) (h : 3*t+3≤d) (v : test t (muestra t (d%vuelta t))=true) :
    Relojes d t := by
  let m := muestra t (d%vuelta t)
  have u : 3^t≤3^d := Nat.pow_le_pow_right (by decide) (by omega)
  have l : 3^t≤m := CodexBAvocetasElBordeVuelveEnUnMapaFinito.grande ..
  have e : 3^d ≡ m [MOD 2^t] := (reduce (by omega) d).trans
    (CodexBAvocetasElBordeVuelveEnUnMapaFinito.muestra_mod ..).symm
  have z : test t m=true := v
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at z
  unfold Relojes
  rw [columna]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [sumar,sumar,final,final]
    exact (compara le_rfl le_rfl u l e 0 2).mpr z.1.1.1
  · rw [sumar,sumar,final,final]
    exact (compara (by omega) g u l e 1 3).mpr z.1.1.2
  intro k a b
  have r := (cita (by omega) h (by decide : 0≤3) (by omega : k+1≤3)).mp b.1
  have c := (CodexBAvocetasCertificado.lectura ..).mpr ((reuniones u l e 0 (k+1)).mp r)
  interval_cases k
  · rw [z.1.2] at c;contradiction
  · rfl
  rw [z.2] at c;contradiction

theorem ocho_relojes (g : 3≤d) (v : Primero d 8) : Relojes d 8 := by
  have l : d%vuelta 8=30 := (primer_ocho g).mp v
  have u : d%64=30 := l
  apply transporta (by decide) (by omega)
  rw [l]
  decide +kernel

theorem nueve_relojes (g : 3≤d) (v : Primero d 9) : Relojes d 9 := by
  have l : d%vuelta 9=78 := (primer_nueve g).mp v
  have u : d%128=78 := l
  apply transporta (by decide) (by omega)
  rw [l]
  decide +kernel

end CodexBAvocetasLosRelojesDeLasDosFases
#print axioms CodexBAvocetasLosRelojesDeLasDosFases.transporta
#print axioms CodexBAvocetasLosRelojesDeLasDosFases.ocho_relojes
#print axioms CodexBAvocetasLosRelojesDeLasDosFases.nueve_relojes
