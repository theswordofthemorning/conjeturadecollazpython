import CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen

/- Codex B · R1601 · Avocetas. La búsqueda de una llegada mejor por pendiente en una fecha fija se reduce a viajeros hasta la imagen dividida por la pendiente del propio origen. -/
namespace CodexBAvocetasCuantosRivalesExigeCompararPendientes
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina crece por_esquinas inferior)
open CodexBAvocetasUnCuadradoFinitoParaCadaOrigen (Termina hay sigue exacto)
open CodexBAvocetasElDescensoYLaHoraDelPrimerSocio (eje)
open CodexBAvocetasDosTestigosQueCierranElDiagrama (no_cero)
open CodexBAvocetasLaListaMinimaQueDecideCadaRectangulo (Decide Lista hay_lista sirve necesaria)
open CodexBAvocetasDosExtremosDeUnaListaQueSeRepite (Anclas Fila exige)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde separa largo grado)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana decide_rectangulo)
open CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo (periodo gana desde)
open CodexBAvocetasLasEsquinasSeRepitenDesdeElBorde (minima esquina)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
variable {I J : Finset (ℕ × ℕ)}
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Cabe Mismas misma pasa)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo acuerdo alta anclas)
open CodexBAvocetasUnaPruebaDeRepeticionEnElPropioOrigen (copia encima corta)

def hasta (d n : ℕ) := 2^d*iterar d n/3^peso d n

theorem cota (e : iterar k x=iterar d n) (u : 2^k*3^peso d n≤2^d*3^peso k x) :
    x≤hasta d n := by
  have a := Nat.mul_le_mul_right x u
  have b := Nat.mul_le_mul_left (2^d) (Nat.le_add_right (3^peso k x*x) (extra k x))
  rw [←identidad,e] at b
  rw [mul_assoc, mul_assoc (2^d)] at a
  apply (Nat.le_div_iff_mul_le (by positivity : 0<3^peso d n)).mpr
  have g := a.trans b
  rw [mul_left_comm (2^d),mul_comm (3^peso d n)] at g
  exact Nat.le_of_mul_le_mul_left g (by positivity)

theorem acotada : Mejor n d k ↔
    ∃x≤hasta d n,iterar k x=iterar d n ∧
      (2^k*3^peso d n<2^d*3^peso k x ∨ (2^k*3^peso d n=2^d*3^peso k x ∧ x<n)) := by
  constructor
  · rintro ⟨x,e,a⟩
    exact ⟨x,cota e (a.elim (fun h=>h.le) (fun h=>h.1.le)),e,a⟩
  rintro ⟨x,_,e,a⟩
  exact ⟨x,e,a⟩

theorem siempre (d n : ℕ) : n≤hasta d n := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0<3^peso d n)).mpr
  rw [identidad,mul_comm n]
  exact Nat.le_add_right ..

end CodexBAvocetasCuantosRivalesExigeCompararPendientes
#print axioms CodexBAvocetasCuantosRivalesExigeCompararPendientes.cota
#print axioms CodexBAvocetasCuantosRivalesExigeCompararPendientes.acotada
#print axioms CodexBAvocetasCuantosRivalesExigeCompararPendientes.siempre
