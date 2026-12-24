import CodexBAvocetasCuandoDesaparecenTodosLosTritos

/- Codex B · R1853 · Avocetas. Para los dos plazos la magnitud del período suficiente siempre está entre la mitad y los tres medios de dos elevado a la suma de ambos. -/
namespace CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo (Mejor Gana)
open CodexBAvocetasSePuedeDeshacerCualquierTrasladoDeLaImagen (deshace empate)
open CodexBAvocetasLosDosExtremosDeUnaVentanaRectangular (Mismas misma)
open CodexBAvocetasLoQueUnaListaDebeConservarAlSubir (Acuerdo)
open CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen (Seguro real)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Cita Dentro Esquina)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E G H K L M N P Q R : ℕ}
open CodexBAvocetasElPrimerRivalDeLaComparacion (Opcion Busca Inicial opcion existe_inicial cola razon)
open CodexBAvocetasSoloCuentanLosTritosDelRetraso (tritos acota mon sube_peso exceso)
open CodexBAvocetasCopiarSoloElPrimerTestigoDeLaComparacion (paga arriba abajo traslada)
open CodexBAvocetasElPeriodoReducidoDeLosDosRelojes (paso trozo fecha ventana misma_ventana igual_esquina)
open CodexBAvocetasElEncuentroQueInvierteLasDosPendientes (Vuelco orden siempre)
open CodexBAvocetasElPrimerRivalNoPuedeVolverASerPequeno (Primero minimo alta)
open CodexBAvocetasUnTercioPorCadaPasoImpar (Previa)
open CodexBAvocetasElAcuerdoEnUnDestinoPrescrito (Realiza primera alcanza previa fijo)
open CodexBAvocetasCuandoDesaparecenTodosLosTritos (sube_previa copia_real binaria estricta)

theorem cabe (g : ℕ) : 2*3^tritos g≤3*2^g ∧ 2^g<2*3^tritos g := by
  have t : 0<2^g := by positivity
  have v := Nat.pow_log_le_self 3 (show 3*2^g/2≠0 by omega)
  have l := Nat.lt_pow_succ_log_self (by decide : 1<3) (3*2^g/2)
  rw [pow_succ] at l
  unfold tritos
  omega

theorem limites (D g : ℕ) :
    2^(D+g)<2*paso D g ∧ 2*paso D g≤3*2^(D+g) := by
  rw [paso,pow_add,mul_left_comm 2,mul_left_comm 3]
  exact ⟨Nat.mul_lt_mul_of_pos_left (cabe g).2 (by positivity),
    Nat.mul_le_mul_left _ (cabe g).1⟩

theorem tres (g z : ℕ) : z≤tritos g ↔ 2*3^z≤3*2^g := by
  refine ⟨fun l=>?_,acota⟩
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)) (cabe g).1

theorem calculos : tritos 0=0 ∧ tritos 1=1 ∧ tritos 2=1 ∧
    tritos 10=6 ∧ tritos 36=23 ∧ tritos 44=28 ∧ tritos 128=81 := by
  decide +kernel

end CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios
#print axioms CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios.cabe
#print axioms CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios.limites
#print axioms CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios.tres
#print axioms CodexBAvocetasUnPeriodoEntreLaMitadYLosTresMedios.calculos
