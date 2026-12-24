import CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero

/- Codex B · R1608 · Avocetas. El núcleo calcula los bordes de las alturas 108, 180 y 552 mediante las dos fracciones consecutivas. -/
namespace CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja coeficiente primer_descenso equivalen)
open CodexBAvocetasDelCuadradoALosDosRelojesSinLimite (Total completo limita)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo finito amplia intervalo paso)
open CodexBAvocetasDosFraccionesConsecutivas (Par)
open CodexBAvocetasLosDosBordesEnUnaSolaLectura (cociente exacto exacto_sup)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}

theorem valor (c : Par a r b s) (l : a≤H) (u : b≤H) (t : H<a+b) :
    borde H=max (cociente (2^a) (3^r)) (cociente (3^s) (2^b))*H/3 := by
  rw [borde,coef,exacto c l t,exacto_sup c u t]

theorem inicial : borde 108=17244 := by
  have c : Par 65 41 84 53 := by
    constructor <;> decide +kernel
  rw [valor c (by decide : 65≤108) (by decide : 84≤108) (by decide)]
  decide +kernel

theorem medio : borde 180=28740 := by
  have c : Par 149 94 84 53 := by
    constructor <;> decide +kernel
  rw [valor c (by decide : 149≤180) (by decide : 84≤180) (by decide)]
  decide +kernel

theorem ultimo : borde 552=179952 := by
  have c : Par 485 306 84 53 := by
    constructor <;> decide +kernel
  rw [valor c (by decide : 485≤552) (by decide : 84≤552) (by decide)]
  decide +kernel

end CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra
#print axioms CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra.valor
#print axioms CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra.inicial
#print axioms CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra.medio
#print axioms CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra.ultimo
