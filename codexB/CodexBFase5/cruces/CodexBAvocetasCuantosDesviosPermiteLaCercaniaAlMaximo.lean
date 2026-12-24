import CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo

/- Codex B · R1627 · Avocetas. Cada fecha anterior a la penúltima con peso por encima del piso obliga a perder al menos un dieciochoavo del coste extremo. Se cuantifica aparte la última decisión. -/
namespace CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo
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

theorem balance (h : Extrema d a) (v : Previa (d+1) b) :
    2*((defectos d b).card:ℚ)+3*(inversa d a-inversa d b)+
      3*(3*inversa (d+1) b-2*inversa d b)≤
    36*(coste (d+1) a-coste (d+1) b) := by
  have l := suma (d+1) b
  have u := suma (d+1) a
  rw [sum_range_succ] at l u
  linarith only [l,u,total h.1 v,final_impar h.2]

theorem precio (h : Extrema d a) (v : Previa (d+1) b) :
    ((defectos d b).card:ℚ)≤18*(coste (d+1) a-coste (d+1) b) := by
  linarith only [balance h v,domina h.1 v le_rfl,final_cualquiera d b]

theorem lejos (h : Extrema d a) (v : Previa (d+1) b)
    (z : minimo d<peso d b) :
    1≤54*(coste (d+1) a-coste (d+1) b) := by
  linarith only [balance h v,resta h.1 le_rfl z,final_cualquiera d b,
    Nat.cast_nonneg (α:=ℚ) (defectos d b).card]

end CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo
#print axioms CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo.balance
#print axioms CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo.precio
#print axioms CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo.lejos
