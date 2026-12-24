import CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo

/- Codex B · R1651 · Avocetas. Una fecha excesiva cobra dos novenos en ella y otros dos en la misma o en la anterior. Se reserva una casilla más por bloque. -/
namespace CodexBAvocetasElPrecioDeDosSitiosVecinos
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

theorem doble (h : Ras d a) (v : Previa (d+1) b) (l : i+1<d)
    (z : minimo (i+1)<peso (i+1) b) :
    4≤9*(diferencia i a b+diferencia (i+1) a b) := by
  rcases lt_or_eq_of_le (limite v (show i<d+1 by omega)) with g|g
  · unfold diferencia
    linarith only [CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.resta h (by omega) g,
      CodexBAvocetasElPrecioDeCadaPrefijoPorEncimaDelMinimo.resta h l.le z]
  have u := partes i b
  rw [←g] at u
  have w := (siguiente i).1
  have t := Nat.mod_lt (iterar i b) (by decide : 0<2)
  have p : CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.Pausa i := by unfold CodexBAvocetasLasFechasEnQueSePuedePerderMuyPoco.Pausa;omega
  have y : peso (i+1) b=minimo (i+1)+1 := by omega
  linarith only [pesa h p (by omega) y,positiva_dif h v (show i≤d by omega)]

theorem bloque (c : Cuadrado H) (l : L+1≤H) (p : 1<b)
    (t : 3*b+(d+1)+1≤2^L) (h : Ras d a) (v : Previa (d+1) b)
    (u : m+(2*L+3)≤d) :
    4≤9*∑i ∈ range (2*L+3),diferencia (m+i) a b := by
  obtain ⟨i,r,s⟩ := falta c l p v t (show m+1+2*L+1<d+1 by omega)
  rw [show m+1+i=m+i+1 by omega] at s
  have z : ({i,i+1}:Finset ℕ)⊆range (2*L+3) := by
    intro j e
    simp only [mem_insert,mem_singleton] at e
    exact mem_range.mpr (by omega)
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun j=>diferencia (m+j) a b)
    z (fun j q _=>positiva_dif h v (by have := mem_range.mp q;omega))
  rw [sum_pair (show i≠i+1 by omega),←add_assoc m i 1] at g
  exact (doble h v (by omega) s).trans (mul_le_mul_of_nonneg_left g (by norm_num))

end CodexBAvocetasElPrecioDeDosSitiosVecinos
#print axioms CodexBAvocetasElPrecioDeDosSitiosVecinos.doble
#print axioms CodexBAvocetasElPrecioDeDosSitiosVecinos.bloque
