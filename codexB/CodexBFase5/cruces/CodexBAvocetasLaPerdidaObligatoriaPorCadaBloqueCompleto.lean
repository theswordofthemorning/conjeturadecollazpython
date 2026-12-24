import CodexBAvocetasElPrecioDeDosSitiosVecinos

/- Codex B · R1652 · Avocetas. Cada bloque completo de dos veces el largo más tres fechas anteriores a la penúltima pierde un noveno de unidad de entrada. -/
namespace CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto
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

theorem grupos (c : Cuadrado H) (l : L+1≤H) (p : 1<b)
    (t : 3*b+(d+1)+1≤2^L) (h : Ras d a) (v : Previa (d+1) b) (k : ℕ)
    (u : k*(2*L+3)≤d) :
    4*(k:ℚ)≤9*∑i ∈ range (k*(2*L+3)),diferencia i a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at u ⊢
    have f := ih (by omega)
    have g := bloque c l p t h v u
    rw [sum_range_add,Nat.cast_succ]
    linarith only [f,g]

theorem suma_baja (c : Cuadrado H) (l : L+1≤H) (p : 1<b)
    (t : 3*b+(d+1)+1≤2^L) (h : Ras d a) (v : Previa (d+1) b) :
    4*((d/(2*L+3):ℕ):ℚ)≤9*∑i ∈ range d,diferencia i a b := by
  have e := Nat.div_mul_le_self d (2*L+3)
  have u := grupos c l p t h v _ e
  exact u.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono e) fun i q _=>positiva_dif h v (mem_range.mp q).le) (by norm_num))

theorem perdida (c : Cuadrado H) (l : L+1≤H) (p : 1<b)
    (t : 3*b+(d+1)+1≤2^L) (h : Extrema d a) (v : Previa (d+1) b) :
    ((d/(2*L+3):ℕ):ℚ)≤9*(coste (d+1) a-coste (d+1) b) := by
  linarith only [suma_baja c l p t h.1 v,desglose h b,positiva_dif h.1 v le_rfl,
    CodexBAvocetasElUltimoPasoQueHaceMayorElSumando.final_cualquiera d b]

end CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto
#print axioms CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto.grupos
#print axioms CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto.suma_baja
#print axioms CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto.perdida
