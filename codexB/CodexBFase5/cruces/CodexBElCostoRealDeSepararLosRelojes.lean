import CodexBElRelojDelVecinoNoSePuedeAdelantar

/- Codex B · R601. Acotar el producto de la pendiente reducida y el error mediante tres elevado a 41 menor que dos elevado a 65. -/
namespace CodexBElCostoRealDeSepararLosRelojes
open Finset
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open IgualdadIdentitaria (Identicos identicos_trans identicos_symm identicos_refl LlegaA1 llega_a_1_iff Collatz)
open CodexBElMenorYLasDosCabeceras (llegada avanza paso_uno duplica)
open CodexBIdentidad (shortcut)
open CodexBLosTresLugaresDeUnaCandidata (DosRamas)
open CodexBElMargenQueSeMantieneAlDuplicar (Cerca)
open CodexBTodaEntradaAUnaEsUnaUveReal (genuina)
open CodexBUnaUveSinVecinosDeSuClaseEnNingunaEscala (Viva)
open CodexBElSaldoDeImparesAlLlegarAUno (altura saldo traza cruce)
open CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord (Franja)
open CodexBNingunPlazoBastaParaEsasFusiones (Limite arbitrarias sincrona)
open CodexBLaObstruccionAlcanzaCualquierRadioFijo (borde centro)
open CodexBLaProgresionNoPuedeAcompanarAlRecord (pendientes)
open CodexBElRecorridoConservaElCociente (division)
open CodexBLaDesigualdadDeDosRecorridos (intervalo Cotas juntos razon factor reduce)
open CodexBSepararPendientesCercanas (diferencia sentido denominador)
open CodexBElPrecioDeAlejarLosDosRelojes (umbral mismo)
open CodexBAlMenosMediaLongitudDelNumero (redondea)
open CodexBElErrorDependeDeLosPares (ajustada peso_le)
open CodexBSepararPendientesCercanas (mayor menor)
open CodexBElPrecioDeAlejarLosDosRelojes (grande cambia)
open CodexBElRelojDelVecinoNoSePuedeAdelantar (antes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def retraso (t : ℕ) := (24*t+64)/65

theorem producto (s : B≤3^b) (t : B≤2^n) (h : b≤k) :
    B*2^(k-b)≤2^(k+retraso n) := by
  have u : B^41≤2^(b*65) := by
    apply (Nat.pow_le_pow_left s 41).trans
    rw [←pow_mul,mul_comm b 41,pow_mul,mul_comm b 65,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have v : B^24≤2^(n*24) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left t _
  apply (Nat.pow_le_pow_iff_left (n:=65) (by decide)).mp
  rw [mul_pow,show B^65=B^41*B^24 by rw [←pow_add],←pow_mul,←pow_mul]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul u v)).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold retraso;omega)

theorem doble (s : razon d b k a<razon k a d b) (h : b≤k) (v : d≤k) :
    razon d b k a≤2^(k-d) ∧
    razon d b k a*2^(k-b)≤2^(k+retraso (k-d)) := by
  have r := denominador s
  rw [show max (d-k) (k-d)=k-d by omega] at r
  refine ⟨r,producto ?_ r h⟩
  rw [razon,Nat.sub_eq_zero_of_le v,pow_zero,one_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

theorem cota (u : Cotas A B x y (2^(d-a)) (2^(k-b))) (g : A≠B*C)
    (l : y≤C*x+C*(R+1)) (r : C*x≤y+C*R) (m : 0<C)
    (h : B≤2^(k-d)) (e : B*2^(k-b)≤2^(k+retraso (k-d))) (v : d≤k) :
    x<C*(R+2)*2^(k+retraso (k-d)) := by
  have z := h.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show k-d≤k+retraso (k-d) by omega))
  rw [show R+2=R+1+1 by omega,Nat.mul_succ,add_mul]
  rcases lt_or_gt_of_ne g with p|p
  · have s := menor u p r
    rw [mul_add] at s
    apply s.trans_le
    apply Nat.add_le_add
    · rw [mul_comm B]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left C (by omega : R≤R+1)) z
    rw [mul_left_comm B C]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ h).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have s := mayor u p l
  rw [mul_add,mul_comm B (C*(R+1))] at s
  exact s.trans_le (Nat.add_le_add (Nat.mul_le_mul_left _ z) (e.trans (Nat.le_mul_of_pos_left _ m)))

end CodexBElCostoRealDeSepararLosRelojes
#print axioms CodexBElCostoRealDeSepararLosRelojes.producto
#print axioms CodexBElCostoRealDeSepararLosRelojes.doble
#print axioms CodexBElCostoRealDeSepararLosRelojes.cota
