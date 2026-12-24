import CodexBAvocetasElExponenteCuatroQuintos

/- Codex B · R914 · Avocetas. Se conserva sólo la masa del bit elegido. Una unidad testigo aporta una cantidad extra fija y los múltiplos de tres aportan cero. -/
namespace CodexBAvocetasLaMasaDeUnaRespuesta
open Finset
open Salidas (iterar T)
open CodexBAvocetasLosPesosDelBordeExterior (paquetes digito masa hijo impar Valida todas coeficientes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso paquetes
variable {x y z n X D w a b : ℕ}

open CodexBAvocetasLasDesigualdadesDeCadaUnidad (valida maximo regresa doble impar_cota)

open CodexBAvocetasElExponenteCuatroQuintos (escala aporte extra no_neg pos quinta crece positivo holgura)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
variable {f : Fila} {r : Bool}

noncomputable def color (f : Fila) (r : Bool) (x : ℕ) := if f x=r then aporte x else 0

theorem limpia (p : x%3=0) : aporte x=0 := by
  simp [aporte,(valida x).1 p]

theorem no_negativo (f : Fila) (r : Bool) (x : ℕ) : 0≤color f r x := by
  unfold color
  split
  · exact positivo _
  exact le_rfl

theorem unidad (u : Respeta f) (h : x%3≠0) :
    color f (f x) x+1/escala x≤
      color f (f x) (2*x)+(if x%3=2 then color f (f x) (hijo x) else 0) := by
  have d : f (2*x)=f x := CodexBAvocetasReducirTodoElPeriodo.doble u 1 _
  have t := holgura h
  unfold extra at t
  by_cases a : x%3=2
  · have v := (regresa a).2.1
    have b : f (hijo x)=f x := by
      have e := (regresa a).2.2
      rw [T,ite_eq_right (by omega)] at e
      exact (CodexBAvocetasUnaExcepcionConOtroTrito.impar u v).trans (congrArg f e)
    simpa [color,d,b,a] using t
  simpa [color,d,a] using t

theorem uno_mas (u : Respeta f) (p : a%3≠0) (x : ℕ) :
    color f (f a) x+(if x=a then 1/escala a else 0)≤
      color f (f a) (2*x)+(if x%3=2 then color f (f a) (hijo x) else 0) := by
  by_cases c : x=a
  · subst x
    simpa only [ite_true] using unidad u p
  rw [ite_eq_right c,add_zero]
  have r : 0≤color f (f a) (2*x)+(if x%3=2 then color f (f a) (hijo x) else 0) := by
    apply add_nonneg (no_negativo ..)
    split
    · exact no_negativo ..
    exact le_rfl
  by_cases b : x%3=0
  · simpa [color,limpia b] using r
  by_cases e : f x=f a
  · rw [←e]
    exact (le_add_of_nonneg_right (div_nonneg (by norm_num) (no_neg _))).trans (unidad u b)
  rwa [color,ite_eq_right e]

end CodexBAvocetasLaMasaDeUnaRespuesta
#print axioms CodexBAvocetasLaMasaDeUnaRespuesta.limpia
#print axioms CodexBAvocetasLaMasaDeUnaRespuesta.no_negativo
#print axioms CodexBAvocetasLaMasaDeUnaRespuesta.unidad
#print axioms CodexBAvocetasLaMasaDeUnaRespuesta.uno_mas
