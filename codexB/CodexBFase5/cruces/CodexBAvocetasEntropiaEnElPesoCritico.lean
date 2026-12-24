import CodexBAvocetasLaProporcionDelPesoCritico

/- Codex B · R1326 · Avocetas. La entropía de las proporciones finitas tiende a la del cociente de logaritmos. -/
namespace CodexBAvocetasEntropiaEnElPesoCritico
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

noncomputable def entropia (p : ℝ) : ℝ :=
  -(p*Real.log p)-(1-p)*Real.log (1-p)

theorem tiende : Tendsto (fun d=>entropia (fraccion d)) atTop (𝓝 (entropia alfa)) := by
  have a := interior
  have h : Tendsto (fun d=>1-fraccion d) atTop (𝓝 (1-alfa)) :=
    tendsto_const_nhds.sub limite
  exact (limite.mul (limite.log a.1.ne')).neg.sub
    (h.mul (h.log (sub_pos.mpr a.2).ne'))

theorem valor {x y : ℝ} (p : 0<x) (v : x<y) :
    y*entropia (x/y)=y*Real.log y-x*Real.log x-(y-x)*Real.log (y-x) := by
  have a := p.trans v
  have b := sub_pos.mpr v
  have c : 1-x/y=(y-x)/y := by rw [sub_div,div_self a.ne']
  rw [entropia,c,Real.log_div p.ne' a.ne',Real.log_div b.ne' a.ne']
  field_simp
  ring

theorem forma (l : 4≤d) :
    d*entropia (fraccion d)=(d:ℝ)*Real.log d-umbral d*Real.log (umbral d)-
      ((d-umbral d:ℕ):ℝ)*Real.log (d-umbral d:ℕ) := by
  obtain ⟨p,h⟩ := dentro l
  rw [fraccion,valor (by exact_mod_cast p) (by exact_mod_cast h),Nat.cast_sub h.le]

end CodexBAvocetasEntropiaEnElPesoCritico
#print axioms CodexBAvocetasEntropiaEnElPesoCritico.tiende
#print axioms CodexBAvocetasEntropiaEnElPesoCritico.valor
#print axioms CodexBAvocetasEntropiaEnElPesoCritico.forma
