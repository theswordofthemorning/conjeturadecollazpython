import CodexBLaObstruccionAlcanzaCualquierRadioFijo

/- Codex B · R590. Ni siquiera un par de fechas distintas puede extender el cruce a una progresión con las pendientes naturales de la escala. -/
namespace CodexBLaProgresionNoPuedeAcompanarAlRecord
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


theorem unico (e : 2^k*3^a=2^d*3^b) : k=d ∧ a=b := by
  have u (i j p q : ℕ) (g : 2^i*3^p=2^j*3^q) : i≤j := by
    by_contra! h
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [pow_add,mul_assoc] at g
    have t := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j) g
    have l : 3^q%2=1 := by rw [Nat.pow_mod];norm_num
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤s)
    rw [pow_add,pow_one,mul_assoc] at t
    omega
  have t : k=d := le_antisymm (u _ _ _ _ e) (u _ _ _ _ e.symm)
  subst k
  exact ⟨rfl,Nat.pow_right_injective (by decide : 2≤3)
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^d) e)⟩

theorem pendientes (l : Limite y) (v : 1≤j) (f : Franja y j x)
    (e : iterar d x = iterar k y) :
    2^k*3^peso d x ≠ 2^d*3^peso k y*3^j := by
  intro h
  rw [mul_assoc,←pow_add] at h
  obtain ⟨rfl,g⟩ := unico h
  exact (sincrona l v f e).ne g

theorem separa (l : Limite y) (v : 1≤j) (f : Franja y j x)
    (e : iterar d x = iterar k y) (t : 0<m) :
    iterar d (x+2^(d+k)*m) ≠ iterar k (y+2^(d+k)*m*3^j) := by
  intro h
  rw [show 2^(d+k)*m=2^d*(2^k*m) by rw [pow_add,mul_assoc],
    show 2^d*(2^k*m)*3^j=2^k*(2^d*m*3^j) by ring,
    (alzar ..).1,(alzar ..).1,e,add_right_inj] at h
  apply pendientes l v f e
  apply Nat.eq_of_mul_eq_mul_right t
  convert h using 1 <;> ring

theorem fallo (l : Limite y) (v : 1≤j) (f : Franja y j x)
    (d k : ℕ) (t : 0<m) :
    ¬∀ i, iterar d (x+m*i) = iterar k (y+m*i*3^j) := by
  intro g
  apply separa l v f (d:=d) (k:=k) (by simpa using g 0) t
  rw [mul_comm _ m]
  exact g _

end CodexBLaProgresionNoPuedeAcompanarAlRecord
#print axioms CodexBLaProgresionNoPuedeAcompanarAlRecord.unico
#print axioms CodexBLaProgresionNoPuedeAcompanarAlRecord.pendientes
#print axioms CodexBLaProgresionNoPuedeAcompanarAlRecord.separa
#print axioms CodexBLaProgresionNoPuedeAcompanarAlRecord.fallo
