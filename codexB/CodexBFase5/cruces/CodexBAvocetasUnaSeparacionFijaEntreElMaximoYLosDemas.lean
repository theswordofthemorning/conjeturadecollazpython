import CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo

/- Codex B · R1628 · Avocetas. Todo resto distinto de la clase extrema pierde al menos un veintisieteavo. Si sólo falla el peso de la penúltima fecha se usa que la última transición anterior era par. -/
namespace CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLasDosDistanciasAlMayorInverso (arriba abajo posterior anterior)
open CodexBAvocetasUnirDosPalabrasDeParidades (junta arma inicial conjunto)
open CodexBAvocetasElErrorDeLosPrimerosBits (iguales)
open CodexBAvocetasSepararDosPalabrasDeParidades (cancela)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente una existe)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa domina final_impar final_cualquiera domina_coste)
open CodexBAvocetasUnaUnicaClaseDeMaximosPorLargo (pesos unico clase traslada)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min un_tercio resta total)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (balance precio lejos)

theorem hasta (v : Previa (d+1) b) (c : (defectos d b).card=0) (t : j<d) :
    peso j b=minimo j := by
  have p : ¬minimo j<peso j b := by
    intro l
    have u : 0<(defectos d b).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr t,l⟩⟩
    omega
  exact le_antisymm (le_of_not_gt p) (limite v (by omega))

theorem ultimo_piso (h : Ras d a) (v : Previa (d+1) b)
    (c : (defectos d b).card=0) (z : minimo d<peso d b) :
    4≤9*(inversa d a-inversa d b) := by
  cases d with
  | zero => simp [peso,minimo] at z
  | succ d =>
    have t := hasta v c (show d<d+1 by omega)
    have g := partes d b
    have f := (siguiente d).1
    have l := Nat.mod_lt (iterar d b) (by decide : 0<2)
    have u : peso (d+1) a=peso d a := by
      rw [h _ le_rfl,h d (by omega)]
      omega
    have w : peso (d+1) b=peso d a+1 := by
      rw [h d (by omega)]
      omega
    have r := un_tercio h (show d≤d+1 by omega)
    rw [inversa,inversa,u,w,pow_succ,pow_succ]
    unfold inversa at r
    rw [show (2:ℚ)^d*2/3^peso d a-2^d*2/(3^peso d a*3)=
      4/3*(2^d/3^peso d a) by ring]
    linarith

theorem separacion (h : Extrema d a) (v : Previa (d+1) b)
    (l : ¬a≡b [MOD 2^(d+1)]) : 1≤27*(coste (d+1) a-coste (d+1) b) := by
  by_cases c : (defectos d b).card=0
  · by_cases z : minimo d<peso d b
    · have t := balance h v
      rw [c,Nat.cast_zero] at t
      linarith only [t,ultimo_piso h.1 v c z,final_cualquiera d b]
    have q : Ras d b := by
      intro j u
      rcases lt_or_eq_of_le u with t|rfl
      · exact hasta v c t
      exact le_antisymm (le_of_not_gt z) (limite v (by omega))
    rcases Nat.mod_two_eq_zero_or_one (iterar d b) with e|e
    · have r : inversa (d+1) b=2*inversa d b := by
        rw [inversa,inversa,partes,e,add_zero,pow_succ]
        ring
      have t := balance h v
      rw [c,Nat.cast_zero] at t
      linarith only [r,t,domina h.1 v le_rfl,un_tercio q le_rfl]
    have t := domina_coste (show Extrema d b from ⟨q,e⟩) (previa h.1)
    exact False.elim (l ((clase h v).mp (le_antisymm t (domina_coste h v))))
  have u : (1:ℚ)≤(defectos d b).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr c
  linarith only [u,precio h v]

end CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas
#print axioms CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas.hasta
#print axioms CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas.ultimo_piso
#print axioms CodexBAvocetasUnaSeparacionFijaEntreElMaximoYLosDemas.separacion
