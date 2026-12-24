import CodexBElCostoRealDeSepararLosRelojes

/- Codex B · R602. Para V arbitrariamente altas los dos relojes libres tienen que leer al menos 65/89 de la longitud binaria, salvo una constante. -/
namespace CodexBMasDeSieteDecimasDeLaLongitud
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
open CodexBElCostoRealDeSepararLosRelojes (retraso doble cota)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem localiza (t : Limite y) (v : 1≤j) (f : Franja y j x) (q : Cerca R (y/3^j) x)
    (e : iterar d x = iterar k y) :
    x<3^j*(R+2)*2^(max d k+retraso (k-d)) := by
  have b : 3≤3^j := Nat.pow_le_pow_right (by decide : 0<3) v
  have r : 3≤3^j*(R+2) := b.trans (Nat.le_mul_of_pos_right _ (by omega))
  have u : 3*2^d≤3^j*(R+2)*2^(max d k+retraso (k-d)) :=
    Nat.mul_le_mul r (Nat.pow_le_pow_right (by decide) (by omega))
  rcases le_total k d with s|s
  · exact (antes t v f e s).trans_le u
  by_cases h : x<2^d
  · omega
  have p := ajustada e
  have l := sentido p ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le ..)).trans
    (show 2^d≤x by omega)) (grande v f)
  obtain ⟨i,o⟩ := doble l (peso_le y k) s
  rw [max_eq_right s]
  exact cota p (cambia t v f e) (borde q).1 (borde q).2 (by positivity) i o s

theorem nueve (t : Limite y) (f : Franja y 2 x) (q : Cerca R (y/9) x)
    (e : iterar d x = iterar k y) :
    Nat.log 2 y≤max d k+retraso (k-d)+Nat.log 2 (90*(R+2)) := by
  have a := f.1
  have r := localiza t (by decide : 1≤2) f q e
  apply redondea (by positivity)
  apply (show y≤10*x by omega).trans_lt
  convert Nat.mul_lt_mul_of_pos_left r (by decide : 0<10) using 1
  ring

theorem largas (R N : ℕ) :
    ∃ y>N, Viva y ∧ LlegaA1 y ∧ ∀ x, Cerca R (y/9) x → ∀ d k, iterar d x = iterar k y →
      (k≤d → Nat.log 2 y≤d+4) ∧
      Nat.log 2 y≤max d k+retraso (k-d)+Nat.log 2 (90*(R+2)) ∧
      65*Nat.log 2 y≤89*max d k+65*Nat.log 2 (90*(R+2))+64 := by
  obtain ⟨y,h,v,g,t⟩ := arbitrarias (max N (13*(3^2*(R+1))))
  refine ⟨y,by omega,v,g,fun x q d k e=>?_⟩
  have f := centro (by omega : 13*(3^2*(R+1))≤y) (le_refl 2) q (by omega)
  have r := nueve t f q e
  refine ⟨CodexBElRelojDelVecinoNoSePuedeAdelantar.nueve t f e,r,?_⟩
  unfold retraso at r
  omega

end CodexBMasDeSieteDecimasDeLaLongitud
#print axioms CodexBMasDeSieteDecimasDeLaLongitud.localiza
#print axioms CodexBMasDeSieteDecimasDeLaLongitud.nueve
#print axioms CodexBMasDeSieteDecimasDeLaLongitud.largas
