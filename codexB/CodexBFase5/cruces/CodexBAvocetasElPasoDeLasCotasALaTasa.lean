import CodexBAvocetasLaTasaDelBinomialCritico

/- Codex B · R1330 · Avocetas. Cualquier contador entre récords y preguntas tiene el mismo exponente en base dos. -/
namespace CodexBAvocetasElPasoDeLasCotasALaTasa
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
open CodexBAvocetasLaTasaDelBinomialCritico (tasa limite_central)

noncomputable def exponente := entropia alfa/Real.log 2

noncomputable def bits (f : ℕ → ℕ) (d : ℕ) := Real.log (f d)/(d*Real.log 2)

theorem encierra (l : 4≤d) {f : ℕ → ℕ}
    (b : (records d).card≤f d) (a : f d≤(preguntas d).card) :
    tasa central d-Real.log (factor d)/d≤tasa f d ∧
    tasa f d≤Real.log 45/d+tasa central d := by
  have p := lt_of_lt_of_le (by decide : 0<1) ((minimo l).trans b)
  have t := crece (positivo d) ((mismo_piso l).trans (Nat.mul_le_mul_left _ b))
  have h := crece p (a.trans (arriba d))
  rw [producto (by unfold factor; positivity) p] at t
  rw [producto (by decide : 0<45) (positivo d)] at h
  unfold tasa
  constructor
  · rw [sub_le_iff_le_add,←add_div,add_comm]
    exact div_le_div_of_nonneg_right t (by positivity)
  rw [←add_div]
  push_cast at h
  exact div_le_div_of_nonneg_right h (by positivity)

theorem limite_tasa {f : ℕ → ℕ} (b : ∀d,(records d).card≤f d)
    (a : ∀d,f d≤(preguntas d).card) :
    Tendsto (tasa f) atTop (𝓝 (entropia alfa)) := by
  have l := limite_central.sub polinomio
  have u := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 45)).add limite_central
  rw [sub_zero] at l
  rw [zero_add] at u
  exact l.squeeze' u (eventually_atTop.2 ⟨4,fun d v=>(encierra v (b d) (a d)).1⟩)
    (eventually_atTop.2 ⟨4,fun d v=>(encierra v (b d) (a d)).2⟩)

theorem universal {f : ℕ → ℕ} (b : ∀d,(records d).card≤f d)
    (a : ∀d,f d≤(preguntas d).card) :
    Tendsto (bits f) atTop (𝓝 exponente) := by
  have v := (limite_tasa b a).div_const (Real.log 2)
  unfold bits exponente
  simpa only [tasa,div_div] using v

end CodexBAvocetasElPasoDeLasCotasALaTasa
#print axioms CodexBAvocetasElPasoDeLasCotasALaTasa.encierra
#print axioms CodexBAvocetasElPasoDeLasCotasALaTasa.limite_tasa
#print axioms CodexBAvocetasElPasoDeLasCotasALaTasa.universal
