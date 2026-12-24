import CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto

/- Codex B · R1653 · Avocetas. Se descuenta un noveno por bloque de la cota uniforme. La expresión final usa sólo enteros y vale en todo el intervalo de largos cubierto. -/
namespace CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen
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
open CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo (tres altura ajusta)
open CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo (Ventana cero unidad orden margen)
open CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana (lugar chico iguales)
open CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo (colision corta falta)
open CodexBAvocetasLaPerdidaExactaDeUnCambio (diferencia)
open CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes (positiva_dif pesa desglose)
open CodexBAvocetasElPrecioDeDosSitiosVecinos (doble bloque)
open CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto (perdida)

def tramo (L : ℕ) := 2*L+3
def divisor (L : ℕ) := 45000*tramo L
def cuota (L d : ℕ) := (6831*tramo L-5000)*d+72500*tramo L

theorem pago {x y : ℚ} (s : 1≤B) (h : 5000*x<759*d+7500)
    (v : (k:ℚ)≤9*(x-y)) (q : d≤B*(k+1)) :
    ((45000*B:ℕ):ℚ)*y<(((6831*B-5000)*d+72500*B:ℕ):ℚ) := by
  have u : (0:ℚ)<B := by exact_mod_cast (show 0<B from s)
  have a : (d:ℚ)≤B*(k+1) := by exact_mod_cast q
  have p := mul_lt_mul_of_pos_left h u
  have r := mul_le_mul_of_nonneg_left v u.le
  rw [Nat.cast_add,Nat.cast_mul (6831*B-5000) d,Nat.cast_sub (show 5000≤6831*B by omega)]
  push_cast
  linarith only [a,p,r]

theorem maximo (h : Previa d a) : 5000*coste d a<759*d+7500 := by
  rw [coste,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact_mod_cast CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.cota h

theorem tasa (c : Cuadrado H) (l : L+1≤H) (p : 1<b)
    (t : 3*b+d+1≤2^L) (v : Previa d b) :
    (divisor L:ℚ)*coste d b<(cuota L d:ℚ) := by
  have z : 1≤tramo L := by unfold tramo;omega
  cases d with
  | zero =>
    have q : 0<cuota L 0 := by unfold cuota;omega
    simpa [coste,extra] using (by exact_mod_cast q : (0:ℚ)<cuota L 0)
  | succ d =>
    obtain ⟨a,_,h⟩ := hay d
    apply pago z (maximo (previa h.1)) (perdida c l p t h v)
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (show 0<tramo L from z)).mp (Nat.lt_succ_self _)

theorem entera (c : Cuadrado H) (l : L+1≤H) (p : 1<b)
    (t : 3*b+d+1≤2^L) (v : Previa d b) :
    divisor L*extra d b<cuota L d*3^peso d b := by
  have g := tasa c l p t v
  rw [coste,←mul_div_assoc,div_lt_iff₀ (by positivity)] at g
  exact_mod_cast g

end CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen
#print axioms CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen.pago
#print axioms CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen.maximo
#print axioms CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen.tasa
#print axioms CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen.entera
