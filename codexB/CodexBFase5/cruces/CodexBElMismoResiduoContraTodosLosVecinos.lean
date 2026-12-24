import CodexBUnCilindroSinCrucesCortos

/- Codex B · R592. Al crecer el plazo basta conservar los bits del mismo récord para excluir todos los vecinos de todas las escalas fijadas. -/
namespace CodexBElMismoResiduoContraTodosLosVecinos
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
open CodexBElSaldoDeImparesAlLlegarAUno (altura valor saldo traza cruce)
open CodexBUnaMarcaQueBajaAlDuplicar (marca dos impar reloj duplica_marca)
open CodexBUnTritoEsUnCaminoReal (vert retorna recorre)
open CodexBLosTresAumentosDeLaMarca (compara grande positivo aumenta peso_real)
open CodexBRecordsDeLaClaseDeUno (Unidad Record lejos natural paridad)
open CodexBUnRecordDaUnaUve (uve techo)
open CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord (Franja estricta)
open CodexBNingunPlazoBastaParaEsasFusiones (Limite arbitrarias sincrona)
open CodexBLaProgresionNoPuedeAcompanarAlRecord (pendientes)
open CodexBLaObstruccionAlcanzaCualquierRadioFijo (borde centro)
open CodexBUnCilindroSinCrucesCortos (bloqueo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Desierto (W R D y : ℕ) :=
  ∀ j, 1≤j → j≤W → ∀ x, Cerca R (y/3^j) x → (j=1 → x%3≠0) →
    ∀ d≤D, ∀ k≤D, iterar d x≠iterar k y

theorem recupera (v : j≤W) (s : 13*(3^W*(R+1))≤y)
    (q : Cerca R ((y+m*3^W)/3^j) x) :
    ∃ z, Cerca R (y/3^j) z ∧ x=z+m*3^(W-j) := by
  have a : R≤y/3^j := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) v)
      (show R≤R+1 by omega)
    rw [mul_comm]
    omega
  have t : m*3^W=m*3^(W-j)*3^j := by rw [mul_assoc,Nat.pow_sub_mul_pow _ v]
  unfold Cerca at q
  rw [t,Nat.add_mul_div_right _ _ (by positivity : 0<3^j)] at q
  exact ⟨x-m*3^(W-j),by unfold Cerca;omega,by omega⟩

theorem franja (t : Franja y j x) (v : 1≤j) : x≤y := by
  have a : 3≤3^j := Nat.pow_le_pow_right (by decide : 0<3) v
  have b := Nat.mul_le_mul_right x a
  have c := t.2.1
  omega

theorem impide (l : Limite y) (p : 2≤W) (s : 13*(3^W*(R+1))≤y)
    (t : 2^D*y<m) : Desierto W R D (y+2^D*m*3^W) := by
  intro j a b x q u d h k w
  obtain ⟨z,v,e⟩ := recupera b s q
  have r : j=1 → z%3≠0 := by
    intro g
    have f := u g
    rw [e] at f
    obtain ⟨i,c⟩ := Nat.exists_eq_add_of_le (by omega : 1≤W-j)
    rw [c,pow_add,pow_one,←mul_assoc,mul_right_comm _ 3] at f
    omega
  have c := centro s b v r
  have g : 2^D*max z y<m*3^(W-j) := by
    rw [max_eq_right (franja c a)]
    exact t.trans_le (Nat.le_mul_of_pos_right m (by positivity))
  rw [e,mul_assoc (2^D) m (3^(W-j)),show 2^D*m*3^W=2^D*(m*3^(W-j))*3^j by
    rw [mul_assoc (2^D),mul_assoc (2^D),mul_assoc,Nat.pow_sub_mul_pow _ b]]
  exact bloqueo l a c g h w

end CodexBElMismoResiduoContraTodosLosVecinos
#print axioms CodexBElMismoResiduoContraTodosLosVecinos.recupera
#print axioms CodexBElMismoResiduoContraTodosLosVecinos.franja
#print axioms CodexBElMismoResiduoContraTodosLosVecinos.impide
