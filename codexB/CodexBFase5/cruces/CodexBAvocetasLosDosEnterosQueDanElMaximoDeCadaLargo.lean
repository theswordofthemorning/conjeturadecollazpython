import CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores

/- Codex B · R1755 · Avocetas. La guía da el sumando y la potencia sin buscar un origen. -/
namespace CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo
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
open CodexBAvocetasLeerLaGuiaYLlevarElCosteConPotenciasEnteras (paso_guia impar potencia nuevo sube cobro)
open CodexBAvocetasElBitSiguienteDeCadaRepresentante (Nodo estado rama bit)
open CodexBAvocetasUnaDeLasDosRamasConservaAlEnteroEstudiado (avanza_nodo inicial)
open CodexBAvocetasUnaListaCalculableParaCadaAlturaYCadaPresupuesto (Vivo lee lista hasta conserva)
open CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores (Menor Cerrada todas)

def guia : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 =>
    let v := guia i
    (if v.2<2*2^i then 3*v.1+2^i else v.1,paso_guia (2^i) v.2)

theorem posicion (h : Ras d x) : guia d=(extra d x,3^peso d x) := by
  induction d with
  | zero => simp [guia,extra,peso]
  | succ d ih =>
    have v := ih fun j u=>h j (by omega)
    have a := potencia h
    rw [guia,v,extra]
    simp only [a,Prod.mk.injEq,and_true]
    rw [paso_guia,partes] at a
    rcases Nat.mod_two_eq_zero_or_one (iterar d x) with t|t
    · rw [t,add_zero] at a
      rw [t,ite_eq_left rfl]
      split
      · have u : 0<3^peso d x := by positivity
        rw [ite_eq_left (by assumption)] at a
        omega
      rfl
    rw [t,pow_succ'] at a
    rw [t,ite_eq_right (by decide : (1:ℕ)≠0)]
    split
    · rfl
    have u : 0<3^peso d x := by positivity
    rw [ite_eq_right (by assumption)] at a
    omega

def ganador (d : ℕ) : ℚ :=
  let r := guia (d+1)
  ((3*r.1+2^(d+1):ℕ):ℚ)/(3*r.2:ℕ)

theorem maximo (h : Extrema (d+1) x) : ganador d=coste (d+2) x := by
  rw [ganador,posicion h.1,coste]
  conv_rhs => rw [extra,partes,h.2,ite_eq_right (by decide : (1:ℕ)≠0),pow_succ' (3:ℚ)]
  simp

end CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo
#print axioms CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo.posicion
#print axioms CodexBAvocetasLosDosEnterosQueDanElMaximoDeCadaLargo.maximo
