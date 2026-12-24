import CodexBElErrorDependeDeLosPares

/- Codex B · R600. Si el vecino usa al menos tantos pasos como la V, necesita casi toda su longitud binaria. -/
namespace CodexBElRelojDelVecinoNoSePuedeAdelantar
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem potencia (h : 2*a≤2*b+t) : 3^a≤3^b*2^t := by
  have q : 3^a≤3^(b+t/2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at q
  apply q.trans
  apply Nat.mul_le_mul_left
  calc
    3^(t/2) ≤ (2^2)^(t/2) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^t := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mitad (h : 2*a+k<2*(b+j)+d) (v : k<d) :
    2*(2^k*3^a)≤(2^d*3^b)*3^j := by
  have t := potencia (a:=a) (b:=b+j) (t:=d-(k+1)) (by omega)
  rw [pow_add] at t
  have u := Nat.mul_le_mul_left (2^(k+1)) t
  rw [mul_left_comm (2^(k+1)) (3^b*3^j),←pow_add 2,Nat.add_sub_of_le v,pow_succ] at u
  convert u using 1 <;> ring

theorem triple (h : Cotas A B x y u v) (t : 2*A≤B*C) (f : 2*(C*x)≤3*y) : x<3*u := by
  have p := Nat.mul_le_mul_right (x+u) t
  have q := Nat.mul_le_mul_left B f
  have e := h.2
  rw [mul_assoc,mul_assoc] at p
  have q' : 2*(B*(C*x))≤3*(B*y) := by convert q using 1 <;> ring
  rw [mul_add C x,mul_add B (C*x)] at p
  by_contra! g
  have r := Nat.mul_le_mul_left B (Nat.mul_le_mul_left C g)
  rw [mul_left_comm C 3,mul_left_comm B 3] at r
  omega

theorem antes (l : Limite y) (v : 1≤j) (f : Franja y j x)
    (e : iterar d x = iterar k y) (t : k≤d) : x<3*2^d := by
  rcases lt_or_eq_of_le t with u|rfl
  · have q := l j v x f d k e
    unfold saldo at q
    exact triple (juntos e) (mitad (j:=j) (by omega) u) f.2.1
  have b := mismo l v f e
  omega

theorem nueve (l : Limite y) (f : Franja y 2 x)
    (e : iterar d x = iterar k y) (t : k≤d) : Nat.log 2 y≤d+4 := by
  have a := f.1
  have b := antes l (by decide : 1≤2) f e t
  exact redondea (by decide : 0<30) (by omega : y<30*2^d)

end CodexBElRelojDelVecinoNoSePuedeAdelantar
#print axioms CodexBElRelojDelVecinoNoSePuedeAdelantar.potencia
#print axioms CodexBElRelojDelVecinoNoSePuedeAdelantar.mitad
#print axioms CodexBElRelojDelVecinoNoSePuedeAdelantar.triple
#print axioms CodexBElRelojDelVecinoNoSePuedeAdelantar.antes
#print axioms CodexBElRelojDelVecinoNoSePuedeAdelantar.nueve
