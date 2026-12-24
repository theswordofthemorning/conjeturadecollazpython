import CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen

/- Codex B · R1654 · Avocetas. A partir de un cuadrado pequeño ya verificado, las ventanas de peso mínimo reducen el borde del cuadrado grande. -/
namespace CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasLaFirmaDelSufijo (partes)
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H J K L M N Q R S U V W X Y Z : ℕ}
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
open CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen (tramo cuota divisor entera)

def borde_nuevo (H L : ℕ) := (coef H*cuota L H-1)/divisor L

theorem mayor (p : 1<n) (v : n≤b) (z : Previa d a)
    (e : iterar k b=iterar d a) (w : 2^k*3^peso d a<2^d*3^peso k b) : 1<a := by
  have y := CodexBAvocetasLosRivalesQuePuedenGanar.radio z e w.le
  by_contra! t
  have c : 2^2≤3^peso 2 a := z 2 (by omega)
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · exact (by decide +kernel : ¬2^2≤3^peso 2 0) c
  exact (by decide +kernel : ¬2^2≤3^peso 2 1) c

theorem limite_precio (c : Cuadrado J) (l : L+1≤J) (p : 1<n)
    (t : 3*reducido H+H+1≤2^L) (v : Vuelco H n) :
    n≤borde_nuevo H L := by
  have r := CodexBAvocetasElBordeReducidoDeLasDosPreguntas.obliga v
  obtain ⟨d,u,k,y,a,b,z,g,f,e,w⟩ := v
  have i := mayor p f z e w
  have h := entera c l i (by omega) z
  have q := CodexBAvocetasCompararDosRelojesEnCualquierOrden.separa y u w
  have m := CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes.resta (g.trans f) (CodexBAvocetasElPrecioDeLaSeparacionEntreLosDosOrigenes.paga e q)
  have j := Nat.mul_le_mul_left (divisor L) ((Nat.mul_le_mul_right _ (f.trans (Nat.le_add_right ..))).trans m)
  rw [←mul_assoc,mul_left_comm (divisor L) (coef H)] at j
  have b₁ : 0<coef H := (CodexBAvocetasCompararDosRelojesEnCualquierOrden.izquierda H).1
  have s := j.trans_lt (Nat.mul_lt_mul_of_pos_left h b₁)
  rw [←mul_assoc (coef H)] at s
  have a₁ := Nat.lt_of_mul_lt_mul_right s
  have v₁ : cuota L d≤cuota L H := Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _
  have x := a₁.trans_le (Nat.mul_le_mul_left _ v₁)
  rw [borde_nuevo,Nat.le_div_iff_mul_le (by unfold divisor tramo;positivity),mul_comm n]
  omega

theorem sube (c : Cuadrado J) (l : L+1≤J) (v : Tramo N)
    (t : 3*reducido H+H+1≤2^L) (u : borde_nuevo H L≤N) : Cuadrado H := by
  intro n p
  by_cases g : n≤N
  · exact CodexBAvocetasDelCuadradoALosDosRelojesSinLimite.limita (v n p g) _ _
  exact CodexBAvocetasLocalizarUnVuelcoCuandoFallaElAcuerdo.evita fun y=>g ((limite_precio c l p t y).trans u)

end CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos
#print axioms CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos.mayor
#print axioms CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos.limite_precio
#print axioms CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos.sube
