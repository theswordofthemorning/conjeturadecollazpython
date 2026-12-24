import CodexBAvocetasElTerminoMayorDelBinomio

/- Codex B · R1324 · Avocetas. Se acota el coeficiente sin factoriales mediante el término máximo de una potencia. -/
namespace CodexBAvocetasElBinomioConSuPropioPeso
open CodexBAvocetasCuantasParejasHayEnLaLista (preguntas)
open CodexBAvocetasLasListasQueSeCuentan (records pendientes cotas)
open CodexBAvocetasElPrimerPesoQueCompensaLaAltura (umbral central ley suficiente piso techo posible positivo)
open CodexBAvocetasSinMargenDeAltura (factor minimo mismo_piso)
open CodexBAvocetasDosCotasAlrededorDelMismoBinomial (arriba ambas razon)
open Finset
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElTerminoMayorDelBinomio (termino mayor)

theorem suma (l : w≤d) : (∑ i∈range (d+1),termino d w i)=d^d := by
  have h := add_pow w (d-w) d
  rw [Nat.add_sub_of_le l] at h
  simpa only [termino,Nat.cast_id] using h.symm

theorem dos (l : w<d) :
    termino d w w≤d^d ∧ d^d≤(d+1)*termino d w w := by
  rw [←suma l.le]
  constructor
  · exact single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr (by omega))
  have b : ∀i∈range (d+1), termino d w i≤termino d w w :=
    fun _ v=>mayor l (Nat.le_of_lt_succ (mem_range.mp v))
  have e := sum_le_sum b
  rwa [sum_const,card_range,smul_eq_mul] at e

theorem dentro (l : 4≤d) : 0<umbral d ∧ umbral d<d := by
  have := piso d
  have := techo d
  omega

end CodexBAvocetasElBinomioConSuPropioPeso
#print axioms CodexBAvocetasElBinomioConSuPropioPeso.suma
#print axioms CodexBAvocetasElBinomioConSuPropioPeso.dos
#print axioms CodexBAvocetasElBinomioConSuPropioPeso.dentro
