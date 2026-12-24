import CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente

/- Codex B · R1750 · Avocetas. Un paso del atajo, una comparación y una multiplicación por tres actualizan las potencias y el gasto con enteros. -/
namespace CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad ultimo)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (coste)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo piso limite siguiente Ras)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay domina_coste)
open CodexBAvocetasElCosteDeEscribirUnaPalabraEncimaDeOtra (total gasto avanza)
open CodexBAvocetasElSaldoYElPresupuestoDeLasAperturas (cargo)
open CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores (pierde)
open CodexBAvocetasLeerElPrimerCruceYLaVisitaEnUnSoloRecorrido (mirar correcto)
open CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun (minimo_le)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N P Q R V W X Y Z : ℕ}
variable {α β γ δ η θ μ ν ω : ℚ}

def paso_guia (p q : ℕ) := if q<2*p then 3*q else q
def impar (z w : ℕ) := if z%2=0 then w else 3*w
def nuevo (q r w : ℕ) := if r<w then (if q<r then 1 else 2) else 0

theorem potencia (h : Ras (i+1) x) :
    paso_guia (2^i) (3^peso i x)=3^peso (i+1) x := by
  have g := siguiente i
  rw [h i (by omega),h (i+1) le_rfl,paso_guia,←pow_succ']
  split
  next l =>
    have t : ¬minimo (i+1)≤minimo i := fun u=>l.not_ge (minimo_le.mp u)
    rw [show minimo (i+1)=minimo i+1 by omega,pow_succ']
  next l =>
    have t : minimo (i+1)≤minimo i := minimo_le.mpr (le_of_not_gt l)
    rw [show minimo (i+1)=minimo i by omega]

theorem sube (i y : ℕ) : impar (iterar i y) (3^peso i y)=3^peso (i+1) y := by
  rw [partes,impar]
  rcases Nat.mod_two_eq_zero_or_one (iterar i y) with t|t
  · rw [t,ite_eq_left rfl,add_zero]
  rw [t,ite_eq_right (by decide),pow_succ']

theorem cobro (i x y : ℕ) :
    nuevo (3^peso i x) (3^peso (i+1) x) (3^peso (i+1) y)=gasto i x y := by
  simp only [nuevo,gasto,avanza,Nat.pow_lt_pow_iff_right (by decide : 1<3)]

end CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras
#print axioms CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras.potencia
#print axioms CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras.sube
#print axioms CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras.cobro
