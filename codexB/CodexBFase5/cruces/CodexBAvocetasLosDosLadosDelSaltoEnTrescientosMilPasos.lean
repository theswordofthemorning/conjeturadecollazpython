import CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra

/- Codex B · R1609 · Avocetas. Se verifican en el núcleo los bordes del cuadrado a 301993 y 301994 y el borde que permite usar una cota de demora de 2456. -/
namespace CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos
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
open CodexBAvocetasLosBordesQuePermitenPasarDeUnaAlturaAOtra (valor inicial medio ultimo)

theorem demora : borde 2456=18753197 := by
  have c : Par 1539 971 1054 665 := by
    constructor <;> decide +kernel
  rw [valor c (by decide : 1539≤2456) (by decide : 1054≤2456) (by decide)]
  decide +kernel

theorem antes : borde 301993=27960625891 := by
  have c : Par 125743 79335 176251 111202 := by
    constructor <;> decide +kernel
  rw [valor c (by decide : 125743≤301993) (by decide : 176251≤301993) (by decide)]
  decide +kernel

theorem despues : borde 301994=1560511011187 := by
  have c : Par 301994 190537 176251 111202 := by
    constructor <;> decide +kernel
  rw [valor c (by decide : 301994≤301994) (by decide : 176251≤301994) (by decide)]
  decide +kernel

end CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos
#print axioms CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos.demora
#print axioms CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos.antes
#print axioms CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos.despues
