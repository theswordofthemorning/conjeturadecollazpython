import CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos

/- Codex B · R1611 · Avocetas. En el cuadrado la copia empieza en el origen dado. Para los orígenes del tramo se determina si se repite la lista completa. -/
namespace CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva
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
open CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos (Datos36 inicio siguiente final_del_censo todos largos)

theorem traslada (t : Cuadrado H) (a : 1<n) (l : D≤H) (u : K≤H) (q : ℕ) :
    Mismas D K n (n+periodo D K*q) := by
  intro d b k c
  have p := a.trans_le (Nat.le_add_right n (periodo D K*q))
  exact (t _ p d (b.trans l) k (c.trans u)).trans
    ((gana b c).trans (t n a d (b.trans l) k (c.trans u)).symm)

theorem copias (t : Cuadrado H) (a : 1<n) (l : D≤H) (u : K≤H) (q : ℕ) :
    Esquina (n+periodo D K*q) D K ↔ Esquina n D K :=
  misma (traslada t a l u q) le_rfl le_rfl

theorem extremos (p : 1<n) (h : Total n) (t : Lista n I) :
    Fila n I ↔ Anclas n I := by
  have c : Cabe (I.sup Prod.fst) (I.sup Prod.snd) I :=
    fun _ e=>⟨Finset.le_sup e,Finset.le_sup e⟩
  rw [prueba (by omega) t c]
  exact and_iff_left (limita h _ _)

theorem primeras (z : Datos36) (p : 1<n) (d : D≤301993) (k : K≤301993) (q : ℕ) :
    Dentro (n+2^D*3^K*q) D K ↔ Dentro n D K :=
  traslada (largos z) p d k q D le_rfl K le_rfl

theorem completas (z : Datos36) (a : 1<n) (l : n≤68719476551) (t : Lista n I) :
    Fila n I ↔ Anclas n I :=
  extremos a (todos z n a l) t

end CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva
#print axioms CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva.traslada
#print axioms CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva.copias
#print axioms CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva.extremos
#print axioms CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva.primeras
#print axioms CodexBAvocetasElPeriodoDesdeLaPrimeraColumnaPositiva.completas
