import CodexBAvocetasEntropiaEnElPesoCritico

/- Codex B · R1327 · Avocetas. El error de la entropía para el logaritmo del binomial es menor o igual que el logaritmo de la longitud más uno. -/
namespace CodexBAvocetasElLogaritmoDelCoeficiente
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

theorem crece (p : 0<n) (l : n≤m) : Real.log n≤Real.log m :=
  Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast l)

theorem producto (p : 0<n) (l : 0<m) :
    Real.log ((n*m:ℕ):ℝ)=Real.log n+Real.log m := by
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

theorem potencia (a b : ℕ) : Real.log ((a^b:ℕ):ℝ)=b*Real.log a := by
  rw [Nat.cast_pow,Real.log_pow]

theorem termino_log (l : 4≤d) :
    Real.log (termino d (umbral d) (umbral d))=
    umbral d*Real.log (umbral d)+((d-umbral d:ℕ):ℝ)*Real.log (d-umbral d:ℕ)+
    Real.log (central d) := by
  obtain ⟨p,h⟩ := dentro l
  have q : 0<d-umbral d := by omega
  rw [termino,show d.choose (umbral d)=central d from rfl,
    producto (by positivity) (positivo d),producto (by positivity) (by positivity),
    potencia,potencia]

theorem cota (l : 4≤d) :
    Real.log (central d)≤d*entropia (fraccion d) ∧
    d*entropia (fraccion d)≤Real.log (central d)+Real.log ((d:ℝ)+1) := by
  obtain ⟨p,h⟩ := dentro l
  have t : 0<termino d (umbral d) (umbral d) := by
    have u := positivo d
    have q : 0<d-umbral d := by omega
    unfold central at u
    unfold termino
    positivity
  obtain ⟨v,r⟩ := dos h
  have g := crece t v
  have b := crece (lt_of_lt_of_le t v) r
  rw [termino_log l,potencia] at g
  rw [potencia,producto (Nat.succ_pos _) t,termino_log l,Nat.cast_succ] at b
  rw [forma l]
  constructor <;> linarith

end CodexBAvocetasElLogaritmoDelCoeficiente
#print axioms CodexBAvocetasElLogaritmoDelCoeficiente.crece
#print axioms CodexBAvocetasElLogaritmoDelCoeficiente.producto
#print axioms CodexBAvocetasElLogaritmoDelCoeficiente.potencia
#print axioms CodexBAvocetasElLogaritmoDelCoeficiente.termino_log
#print axioms CodexBAvocetasElLogaritmoDelCoeficiente.cota
