import CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos

/- Codex B · R1610 · Avocetas. Se explicitan los datos finitos necesarios y la cadena de saltos desde 108 hasta 301993 y todos los plazos del primer intervalo. -/
namespace CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos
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

open CodexBAvocetasLosDosLadosDelSaltoEnTrescientosMilPasos (antes despues demora)
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (prueba)

structure Datos36 : Prop where
  origen : ∀n,1<n → n≤17244 → Acuerdo 108 108 n
  corto : ∀x<35655,Cruza 108 x
  medio : ∀x<1027431,Cruza 180 x
  largo : ∀x<2^36,Cruza 552 x

theorem inicio (a : Datos36) : Cuadrado 108 := by
  apply finito
  rw [inicial]
  exact a.origen

theorem siguiente (a : Datos36) : Cuadrado 180 := by
  apply paso (by decide : 2≤108) (inicio a)
  rw [medio]
  exact fun x h=>a.corto x (by omega)

theorem final_del_censo (a : Datos36) : Cuadrado 552 := by
  apply paso (by decide : 2≤180) (siguiente a)
  rw [ultimo]
  exact fun x h=>a.medio x (by omega)

theorem todos (a : Datos36) : Tramo 68719476551 := by
  apply intervalo (by decide : 2≤552) (final_del_censo a)
  exact fun x h=>a.largo x (by omega)

theorem largos (a : Datos36) : Cuadrado 301993 :=
  amplia (todos a) (by rw [antes];decide)

theorem salto : borde 301993≤68719476551 ∧ 68719476551<borde 301994 := by
  rw [antes,despues]
  decide

end CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos
#print axioms CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.inicio
#print axioms CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.siguiente
#print axioms CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.final_del_censo
#print axioms CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.todos
#print axioms CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.largos
#print axioms CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.salto
