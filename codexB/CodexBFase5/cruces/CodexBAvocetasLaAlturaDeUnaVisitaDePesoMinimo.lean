import CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado

/- Codex B · R1647 · Avocetas. En una fecha de peso mínimo el valor de la trayectoria queda por debajo de tres veces el origen más la longitud y uno. -/
namespace CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q R S U V W X Y Z : ℕ}
open CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria (inversa coste positiva acota suma estricto)
open CodexBAvocetasLaPalabraDePesoMinimoEnCadaPrefijo (minimo Ras piso limite siguiente)
open CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo (defectos abajo_min)
open CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco (distinta)
open CodexBAvocetasUnaPalabraParaCadaListaDePesos (mismo_resto)
open CodexBAvocetasUnaRepeticionDescartaLaRama (vuelta)
open CodexBAvocetasElRelojCeroYElPrimerCruceDeTerras (Cruza Baja equivalen)
open CodexBAvocetasElPasoEntreUnCuadradoYUnIntervaloEntero (Cuadrado Tramo finito amplia intervalo)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasCompararDosRelojesEnCualquierOrden (coef borde)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco)
open CodexBAvocetasElBordeReducidoDeLasDosPreguntas (reducido)
open CodexBAvocetasElUltimoPasoQueHaceMayorElSumando (Extrema hay previa)
open CodexBAvocetasCuantosDesviosPermiteLaCercaniaAlMaximo (precio)
open CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado (inferior sin_ciclo distintas)

theorem exacto (i n : ℕ) : (iterar i n:ℚ)*inversa i n=n+coste i n := by
  have e : (2:ℚ)^i*iterar i n=3^peso i n*n+extra i n := by
    exact_mod_cast identidad i n
  unfold inversa coste
  field_simp
  linarith only [e]

theorem tres (h : peso i n=minimo i) : 1<3*inversa i n := by
  rw [inversa,h,←mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.estricto i

theorem altura (v : Previa d n) (u : i<d) (h : peso i n=minimo i) :
    iterar i n<3*n+d+1 := by
  have w := estricto (show Previa i n from fun j h=>v j (h.trans u))
  have a := mul_le_mul_of_nonneg_left (tres h).le (Nat.cast_nonneg (α:=ℚ) (iterar i n))
  rw [mul_one,mul_left_comm,exacto] at a
  have t : (i:ℚ)<d := by exact_mod_cast u
  have y : (iterar i n:ℚ)<3*n+d+1 := by
    linarith only [a,t,w,Nat.cast_nonneg (α:=ℚ) i]
  exact_mod_cast y

theorem ajusta (p i n : ℕ) :
    inversa (p+i) n*3^peso i (iterar p n)=inversa p n*2^i := by
  rw [inversa,inversa,CodexBAvocetasElPrecioDeNoCoincidir.suma,pow_add,pow_add]
  field_simp

end CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo
#print axioms CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.exacto
#print axioms CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.tres
#print axioms CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.altura
#print axioms CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.ajusta
