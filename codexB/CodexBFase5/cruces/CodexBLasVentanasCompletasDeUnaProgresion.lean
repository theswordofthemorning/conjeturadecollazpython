import CodexBElMismoResiduoContraTodosLosVecinos

/- Codex B · R593. Cada progresión admite puntos arbitrariamente altos con todas las ventanas prefijadas en una misma clase. -/
namespace CodexBLasVentanasCompletasDeUnaProgresion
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
open CodexBElMismoResiduoContraTodosLosVecinos (Desierto impide)
open CodexBElMargenQueSeMantieneAlDuplicar (Radio central)
open CodexBElPrefijoQueAdmiteMultiplosDeTres (Sala)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def Comparten (a W R y : ℕ) :=
  ∀ j≤W, ∀ x, Cerca R (y/3^j) x → Identicos a x

theorem llena (h : Radio R (Sala a W) (y/3^W)) :
    Comparten a W R y := by
  intro j v x q
  have m : R≤R*3^(W-j) := Nat.le_mul_of_pos_right R (by positivity)
  have f := CodexBLasVentanasBajoUnaUve.reduce
    (R:=R) (m:=3^(W-j)) (x:=y/3^j) (y:=x)
    (by unfold Cerca at *;omega) (by positivity)
  rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le v] at f
  have t := h _ f (W-j) (by omega) (x%3^(W-j)) (Nat.mod_lt _ (by positivity))
  rwa [mul_comm,Nat.div_add_mod] at t

theorem progresion (l : 0<a) (v : 0<m) (p W R N : ℕ) :
    ∃ t>N, Radio R (Sala a W) (p+t*m) := by
  obtain ⟨q,b⟩ := CodexBBloquesDeTresEnTodasLasEscalas.margen l
    (by decide : 0<1) W (N*m) (p+m+R)
  have s : N*m<q := by
    obtain ⟨d,h,u,_⟩ := (central b).1
    rw [mul_one] at u
    have := Nat.lt_two_pow_self (n:=d)
    omega
  have t : N≤q/m := (Nat.le_div_iff_mul_le v).mpr s.le
  have e := Nat.mod_add_div q m
  have f := Nat.mod_lt q v
  rw [mul_comm m] at e
  refine ⟨q/m+1,by omega,fun i u=>(b _ ?_).2⟩
  rw [Nat.succ_mul] at u
  unfold Cerca at *
  omega

theorem eleva (l : 0<a) (v : 0<m) (y W R N : ℕ) :
    ∃ t>N, Comparten a W R (y+m*t*3^W) := by
  obtain ⟨t,h,q⟩ := progresion l v (y/3^W) W R N
  exact ⟨t,h,llena (by rw [Nat.add_mul_div_right _ _ (by positivity),mul_comm m t];exact q)⟩

end CodexBLasVentanasCompletasDeUnaProgresion
#print axioms CodexBLasVentanasCompletasDeUnaProgresion.llena
#print axioms CodexBLasVentanasCompletasDeUnaProgresion.progresion
#print axioms CodexBLasVentanasCompletasDeUnaProgresion.eleva
