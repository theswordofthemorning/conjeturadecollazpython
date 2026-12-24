import CodexBAvocetasDosRamasSinDobleCuenta

/- Codex B · R916 · Avocetas. Para toda unidad a y X mayor que a, al menos (X/a)^(4/5) dividido por 409500000 unidades de [X,2X) responden como a. La conclusión sólo usa potencias enteras. -/
namespace CodexBAvocetasCuatroQuintosEnCadaIntervalo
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

open CodexBAvocetasLaMasaDeUnaRespuesta (color limpia no_negativo uno_mas)

open CodexBAvocetasDosRamasSinDobleCuenta (borde)

def ventana (X : ℕ) (f : Fila) (r : Bool) :=
  (Ico X (2*X)).filter fun x=>x%3≠0 ∧ f x=r

theorem pertenece : x∈ventana X f r ↔ (X≤x ∧ x<2*X) ∧ x%3≠0 ∧ f x=r := by
  simp [ventana]

theorem alto (p : 0<X) (v : X≤x) : aporte x≤409500000/escala X := by
  have t : (masa x:ℝ)≤4095 := by exact_mod_cast maximo x
  unfold aporte
  apply div_le_div₀ (by norm_num) _ (pos p) (crece v)
  linarith

theorem suma (p : 0<X) (f : Fila) (r : Bool) :
    (∑ x∈Ico X (2*X), color f r x)≤
      ((ventana X f r).card:ℝ)*409500000/escala X := by
  calc
    _ = ∑ x∈ventana X f r, aporte x := by
      rw [ventana,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : i%3=0
      · simp [limpia h,color,h]
      simp [color,h]
    _ ≤ ∑ _x∈ventana X f r, 409500000/escala X :=
      sum_le_sum fun x h=>alto p (pertenece.mp h).1.1
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_assoc]

theorem real (u : Respeta f) (p : a%3≠0) (c : a<X) :
    escala X≤((ventana X f (f a)).card:ℝ)*409500000*escala a := by
  have h := (borde u p c).trans (suma (by omega : 0<X) f (f a))
  have t := (div_le_div_iff₀ (pos (by omega : 0<a)) (pos (by omega : 0<X))).mp h
  rwa [one_mul] at t

theorem entero (u : Respeta f) (p : a%3≠0) (c : a<X) :
    X^4≤((ventana X f (f a)).card*409500000)^5*a^4 := by
  have t := pow_le_pow_left₀ (no_neg _) (real u p c) 5
  rw [mul_pow,quinta,quinta] at t
  exact_mod_cast t

end CodexBAvocetasCuatroQuintosEnCadaIntervalo
#print axioms CodexBAvocetasCuatroQuintosEnCadaIntervalo.pertenece
#print axioms CodexBAvocetasCuatroQuintosEnCadaIntervalo.alto
#print axioms CodexBAvocetasCuatroQuintosEnCadaIntervalo.suma
#print axioms CodexBAvocetasCuatroQuintosEnCadaIntervalo.real
#print axioms CodexBAvocetasCuatroQuintosEnCadaIntervalo.entero
