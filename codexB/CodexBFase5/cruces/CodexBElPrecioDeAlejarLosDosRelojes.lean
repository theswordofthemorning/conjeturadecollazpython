import CodexBSepararPendientesCercanas

/- Codex B · R597. Al menos uno de los relojes debe crecer con las cifras del vecino. La separación de relojes también aparece en la cota. -/
namespace CodexBElPrecioDeAlejarLosDosRelojes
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem cambia (l : Limite y) (v : 1≤j) (f : Franja y j x)
    (e : iterar d x = iterar k y) :
    razon k (peso d x) d (peso k y)≠razon d (peso k y) k (peso d x)*3^j := by
  intro h
  apply pendientes l v f e
  rw [factor k _ d (peso k y),factor d _ k (peso d x),min_comm d k,
    min_comm (peso k y) (peso d x),h]
  ring

theorem grande (v : 1≤j) (f : Franja y j x) : 2*x≤y := by
  have t := f.2.1
  have a := Nat.mul_le_mul_right x
    (show 3≤3^j from Nat.pow_le_pow_right (by decide : 0<3) v)
  omega

theorem umbral (l : Limite y) (v : 1≤j) (f : Franja y j x) (q : Cerca R (y/3^j) x)
    (e : iterar d x = iterar k y) :
    x<2^(max (d-k) (k-d))*(3^j*(R+1+2^(max d k))) := by
  have u := reduce e
  have t := (Nat.pow_le_pow_right (n:=2) (by decide) (le_max_left d k))
  have s := (Nat.pow_le_pow_right (n:=2) (by decide) (le_max_right d k))
  by_cases h : x<2^d
  · exact h.trans_le (t.trans ((show 2^max d k≤R+1+2^max d k by omega).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0<3^j)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))))
  have b := denominador (sentido u (by omega) (grande v f))
  obtain ⟨i,a⟩ := borde q
  have z : 3^j*x≤y+3^j*(R+1) := a.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by omega : R≤R+1)) _)
  rw [mul_add (3^j)]
  apply (diferencia u (cambia l v f e) i z t s (by positivity)).trans_le
  exact Nat.mul_le_mul_right _ b

theorem mismo (l : Limite y) (v : 1≤j) (f : Franja y j x)
    (e : iterar d x = iterar d y) : x<2^d := by
  have t := sincrona l v f e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le v
  have b : peso d x≤peso d y+k := by omega
  have r : 2*(3^k*x)≤y := by
    have a := f.2.1
    rw [pow_add,pow_one,mul_assoc] at a
    omega
  by_contra! h
  have p := (intervalo y d).1
  have q := (intervalo x d).2
  rw [e] at q
  have u := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) b)
    (by omega : x+2^d≤2*x)
  rw [pow_add,show 3^peso d y*3^k*(2*x)=3^peso d y*(2*(3^k*x)) by ring] at u
  exact (p.trans_lt q).not_ge (u.trans (Nat.mul_le_mul_left _ r))

end CodexBElPrecioDeAlejarLosDosRelojes
#print axioms CodexBElPrecioDeAlejarLosDosRelojes.cambia
#print axioms CodexBElPrecioDeAlejarLosDosRelojes.grande
#print axioms CodexBElPrecioDeAlejarLosDosRelojes.umbral
#print axioms CodexBElPrecioDeAlejarLosDosRelojes.mismo
