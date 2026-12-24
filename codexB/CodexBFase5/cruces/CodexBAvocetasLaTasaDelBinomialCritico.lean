import CodexBAvocetasLosFactoresQueNoCambianLaTasa

/- Codex B · R1329 · Avocetas. El límite de los logaritmos normalizados del coeficiente es la entropía del peso crítico relativo. -/
namespace CodexBAvocetasLaTasaDelBinomialCritico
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
open CodexBAvocetasLosFactoresQueNoCambianLaTasa (uno polinomio)

noncomputable def tasa (f : ℕ → ℕ) (d : ℕ) := Real.log (f d)/d

theorem valor (l : 4≤d) :
    entropia (fraccion d)-Real.log ((d:ℝ)+1)/d≤tasa central d ∧
    tasa central d≤entropia (fraccion d) := by
  have p : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  obtain ⟨a,b⟩ := cota l
  unfold tasa
  constructor
  · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ p,mul_comm]
    exact b
  rw [div_le_iff₀ p,mul_comm]
  exact a

theorem limite_central : Tendsto (tasa central) atTop (𝓝 (entropia alfa)) := by
  have v := tiende.sub uno
  rw [sub_zero] at v
  exact v.squeeze' tiende (eventually_atTop.2 ⟨4,fun _ l=>(valor l).1⟩)
    (eventually_atTop.2 ⟨4,fun _ l=>(valor l).2⟩)

end CodexBAvocetasLaTasaDelBinomialCritico
#print axioms CodexBAvocetasLaTasaDelBinomialCritico.valor
#print axioms CodexBAvocetasLaTasaDelBinomialCritico.limite_central
