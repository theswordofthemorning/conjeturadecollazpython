import CodexBAvocetasElLogaritmoDelCoeficiente

/- Codex B · R1328 · Avocetas. Al dividir los logaritmos por la altura se anulan los costes polinómicos demostrados. -/
namespace CodexBAvocetasLosFactoresQueNoCambianLaTasa
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo)
open CodexBAvocetasSinMargenDeAltura (factor minimo mismo_piso)
open CodexBAvocetasDosCotasAlrededorDelMismoBinomial (arriba ambas razon)
open Finset
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElTerminoMayorDelBinomio (termino mayor)
open CodexBAvocetasElBinomioConSuPropioPeso (dos dentro)
open Filter Topology
open CodexBAvocetasLaProporcionDelPesoCritico (alfa fraccion interior limite)
open CodexBAvocetasEntropiaEnElPesoCritico (entropia tiende forma)
open CodexBAvocetasElLogaritmoDelCoeficiente (crece producto cota)

theorem desaparece : Tendsto (fun d:ℕ=>Real.log d/d) atTop (𝓝 0) := by
  have a := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  simpa only [Real.rpow_one,Function.comp_def] using a.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem uno : Tendsto (fun d:ℕ=>Real.log ((d:ℝ)+1)/d) atTop (𝓝 0) := by
  have h : Tendsto (fun d:ℕ=>Real.log 2/d+Real.log d/d) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add desaparece
  apply desaparece.squeeze' h
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d l
    have a : (1:ℝ)≤d := by exact_mod_cast l
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d l
  have a : (1:ℝ)≤d := by exact_mod_cast l
  rw [←add_div,←Real.log_mul (by norm_num) (by linarith)]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by linarith) (by linarith)) (by linarith)

theorem calcula (d : ℕ) :
    Real.log (factor d)/d=
      12*(Real.log 4/d+4*(Real.log ((d:ℝ)+1)/d))+Real.log 2/d+
      2*(Real.log ((d:ℝ)+1)/d) := by
  simp only [factor,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  ring

theorem polinomio : Tendsto (fun d:ℕ=>Real.log (factor d)/d) atTop (𝓝 0) := by
  have a := tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)
  have b := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  have v := (((a.add (uno.const_mul 4)).const_mul 12).add b).add (uno.const_mul 2)
  simp only [calcula]
  simpa only [mul_zero,add_zero] using v

end CodexBAvocetasLosFactoresQueNoCambianLaTasa
#print axioms CodexBAvocetasLosFactoresQueNoCambianLaTasa.desaparece
#print axioms CodexBAvocetasLosFactoresQueNoCambianLaTasa.uno
#print axioms CodexBAvocetasLosFactoresQueNoCambianLaTasa.calcula
#print axioms CodexBAvocetasLosFactoresQueNoCambianLaTasa.polinomio
