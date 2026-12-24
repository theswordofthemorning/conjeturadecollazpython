import CodexBLaProgresionNoPuedeAcompanarAlRecord

/- Codex B · R591. En cada plazo D la misma obstrucción descarta todas las parejas de relojes hasta D en una casilla de D bits, tras un umbral. -/
namespace CodexBUnCilindroSinCrucesCortos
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


variable {D : ℕ}

theorem domina (x d : ℕ) : iterar d x≤2^d*x := by
  induction d with
  | zero => simp [iterar]
  | succ d ih =>
    rw [CodexBVisita.paso,pow_succ',mul_assoc]
    unfold T
    split <;> omega

theorem desplaza (h : d≤D) (x m : ℕ) :
    iterar d (x+2^D*m) = iterar d x+(3^peso d x*2^(D-d))*m := by
  rw [show 2^D*m=2^d*(2^(D-d)*m) by rw [←mul_assoc,mul_comm (2^d),Nat.pow_sub_mul_pow _ h],
    (alzar ..).1,mul_assoc]

theorem pequeno (u : x<m) (v : y<m) (h : x+a*m=y+b*m) : x=y := by
  have e := congrArg (fun n=>n%m) h
  change (x+a*m)%m=(y+b*m)%m at e
  rwa [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at e

theorem bloqueo (l : Limite y) (v : 1≤j) (f : Franja y j x)
    (r : 2^D*max x y<m) (a : d≤D) (b : k≤D) :
    iterar d (x+2^D*m)≠iterar k (y+2^D*m*3^j) := by
  have s := (domina x d).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<2) a) (le_max_left x y))
  have t := (domina y k).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<2) b) (le_max_right x y))
  intro h
  rw [mul_assoc (2^D),desplaza a,desplaza b,mul_comm m,←mul_assoc _ (3^j) m] at h
  have e := pequeno (s.trans_lt r) (t.trans_lt r) h
  rw [e,add_right_inj] at h
  have c := Nat.eq_of_mul_eq_mul_right (by omega : 0<m) h
  apply pendientes l v f e
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^D)
  calc
    _ = (3^peso d x*2^(D-d))*(2^d*2^k) := by
      rw [show 3^peso d x*2^(D-d)*(2^d*2^k)=3^peso d x*2^k*(2^(D-d)*2^d) by ring,
        Nat.pow_sub_mul_pow _ a]
      ring
    _ = _ := by
      rw [c,show 3^peso k y*2^(D-k)*3^j*(2^d*2^k)=
        3^peso k y*3^j*2^d*(2^(D-k)*2^k) by ring,Nat.pow_sub_mul_pow _ b]
      ring

end CodexBUnCilindroSinCrucesCortos
#print axioms CodexBUnCilindroSinCrucesCortos.domina
#print axioms CodexBUnCilindroSinCrucesCortos.desplaza
#print axioms CodexBUnCilindroSinCrucesCortos.pequeno
#print axioms CodexBUnCilindroSinCrucesCortos.bloqueo
