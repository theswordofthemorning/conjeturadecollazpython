import CodexBAvocetasElPasoDeLasCotasALaTasa

/- Codex B · R1331 · Avocetas. El número de récords, el de preguntas reducidas y el original tienen el mismo exponente explícito. -/
namespace CodexBAvocetasLaTasaExactaDeLasTresListas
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
open CodexBAvocetasElPasoDeLasCotasALaTasa (bits exponente universal)

theorem originales : Tendsto (bits fun d=>(preguntas d).card) atTop (𝓝 exponente) :=
  universal (fun d=>(cotas d).1.trans (cotas d).2.1) (fun _=>le_rfl)

theorem reducidas : Tendsto (bits fun d=>(pendientes d).card) atTop (𝓝 exponente) :=
  universal (fun d=>(cotas d).1) (fun d=>(cotas d).2.1)

theorem maximas : Tendsto (bits fun d=>(records d).card) atTop (𝓝 exponente) :=
  universal (fun _=>le_rfl) (fun d=>(cotas d).1.trans (cotas d).2.1)

end CodexBAvocetasLaTasaExactaDeLasTresListas
#print axioms CodexBAvocetasLaTasaExactaDeLasTresListas.originales
#print axioms CodexBAvocetasLaTasaExactaDeLasTresListas.reducidas
#print axioms CodexBAvocetasLaTasaExactaDeLasTresListas.maximas
