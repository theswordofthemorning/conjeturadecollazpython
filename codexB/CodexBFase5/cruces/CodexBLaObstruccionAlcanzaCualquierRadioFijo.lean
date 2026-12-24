import CodexBNingunPlazoBastaParaEsasFusiones

/- Codex B · R589. Todo menú finito de tritos y desplazamientos cae en las franjas de una misma V por encima de cualquier umbral. -/
namespace CodexBLaObstruccionAlcanzaCualquierRadioFijo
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem borde (q : Cerca R (y/3^j) x) :
    y≤3^j*x+3^j*(R+1) ∧ 3^j*x≤y+3^j*R := by
  have a := Nat.mul_le_mul_left (3^j) q.1
  have b := Nat.mul_le_mul_left (3^j) q.2
  rw [mul_add] at a b
  have l := Nat.mod_lt y (by positivity : 0<3^j)
  have h := Nat.mod_add_div y (3^j)
  rw [Nat.mul_succ]
  omega

theorem centro (s : 13*(3^W*(R+1))≤y) (v : j≤W)
    (q : Cerca R (y/3^j) x) (u : j=1 → x%3≠0) : Franja y j x := by
  obtain ⟨l,h⟩ := borde q
  have b := Nat.mul_le_mul_right (R+1) (Nat.pow_le_pow_right (by decide : 0<3) v)
  rw [Nat.mul_succ] at b l
  have a : 0<3^j := by positivity
  have c : 2*(3^j*R)≤y := by omega
  exact ⟨by omega,by omega,u⟩

theorem comun (W R N : ℕ) :
    ∃ y>N, Viva y ∧ LlegaA1 y ∧
      ∀ j, 1≤j → j≤W → ∀ x, Cerca R (y/3^j) x → (j=1 → x%3≠0) →
      ∀ d k, iterar d x = iterar k y → saldo d x-saldo k y<2*(j:ℤ) := by
  obtain ⟨y,h,t,g,f⟩ := arbitrarias (max N (13*(3^W*(R+1))))
  exact ⟨y,by omega,t,g,fun j l v x q u=>f j l x (centro (by omega) v q u)⟩

theorem ninguno (W R N : ℕ) :
    ∃ y>N, Viva y ∧ LlegaA1 y ∧
      ∀ j, 1≤j → j≤W → ∀ x, Cerca R (y/3^j) x → (j=1 → x%3≠0) →
      ∀ d, ¬(iterar d x = iterar d y ∧ peso d x=peso d y+j) := by
  obtain ⟨y,h,t,g,f⟩ := comun W R N
  refine ⟨y,h,t,g,fun j l v x q u d e=>?_⟩
  have b := f j l v x q u d d e.1
  unfold saldo at b
  rw [e.2] at b
  omega

end CodexBLaObstruccionAlcanzaCualquierRadioFijo
#print axioms CodexBLaObstruccionAlcanzaCualquierRadioFijo.borde
#print axioms CodexBLaObstruccionAlcanzaCualquierRadioFijo.centro
#print axioms CodexBLaObstruccionAlcanzaCualquierRadioFijo.comun
#print axioms CodexBLaObstruccionAlcanzaCualquierRadioFijo.ninguno
