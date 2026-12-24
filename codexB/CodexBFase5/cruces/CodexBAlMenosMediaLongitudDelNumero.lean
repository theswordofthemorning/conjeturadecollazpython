import CodexBElPrecioDeAlejarLosDosRelojes

/- Codex B · R598. En ciertas V la reunión con cualquier vecino del cociente por nueve exige al menos media longitud binaria salvo una constante explícita. -/
namespace CodexBAlMenosMediaLongitudDelNumero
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


def plazo (R y : ℕ) :=
  ∀ x, Cerca R (y/9) x → ∀ d k, iterar d x = iterar k y →
    Nat.log 2 y≤max d k+max (d-k) (k-d)+Nat.log 2 (90*(R+2))

theorem redondea (s : 0<C) (t : y<C*2^D) : Nat.log 2 y≤D+Nat.log 2 C := by
  have a := Nat.log_mono_right (b:=2) t.le
  rw [mul_comm,CodexBUnaMarcaQueBajaAlDuplicar.reloj s] at a
  omega

theorem numero (h : 13*(3^2*(R+1))≤y) (l : Limite y) : plazo R y := by
  intro x c d k e
  have f := centro h (le_refl 2) c (by omega)
  have g := umbral l (by decide : 1≤2) f c e
  have t : y≤10*x := by have a := f.1;omega
  have r : R+1+2^max d k≤(R+2)*2^max d k := by
    have z := Nat.le_mul_of_pos_right (R+1) (by positivity : 0<2^max d k)
    rw [show R+2=R+1+1 by omega,Nat.succ_mul]
    omega
  apply redondea (by positivity)
  apply (t.trans_lt (Nat.mul_lt_mul_of_pos_left g (by decide : 0<10))).trans_le
  have b := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left (2^max (d-k) (k-d))
    (Nat.mul_le_mul_left (3^2) r))
  convert b using 1
  rw [pow_add]
  ring

theorem simultanea (l : Limite y) (f : Franja y 2 x) (e : iterar d x = iterar d y) :
    Nat.log 2 y≤d+3 := by
  have r := mismo l (by decide : 1≤2) f e
  have a := f.1
  exact redondea (by decide : 0<10) (by omega : y<10*2^d)

theorem largas (R N : ℕ) :
    ∃ y>N, Viva y ∧ LlegaA1 y ∧ plazo R y ∧
      ∀ x, Cerca R (y/9) x → ∀ d, iterar d x = iterar d y → Nat.log 2 y≤d+3 := by
  obtain ⟨y,t,v,g,l⟩ := arbitrarias (max N (13*(3^2*(R+1))))
  exact ⟨y,by omega,v,g,numero (by omega) l,
    fun _ c _ e=>simultanea l (centro (by omega) (le_refl 2) c (by omega)) e⟩

theorem mitad (f : plazo R y) (t : Cerca R (y/9) x) (e : iterar d x = iterar k y) :
    Nat.log 2 y≤2*max d k+Nat.log 2 (90*(R+2)) := by
  have v := f _ t _ _ e
  omega

end CodexBAlMenosMediaLongitudDelNumero
#print axioms CodexBAlMenosMediaLongitudDelNumero.redondea
#print axioms CodexBAlMenosMediaLongitudDelNumero.numero
#print axioms CodexBAlMenosMediaLongitudDelNumero.simultanea
#print axioms CodexBAlMenosMediaLongitudDelNumero.largas
#print axioms CodexBAlMenosMediaLongitudDelNumero.mitad
