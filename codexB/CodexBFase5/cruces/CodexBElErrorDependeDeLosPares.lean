import CodexBAlMenosMediaLongitudDelNumero

/- Codex B · R599. Un paso impar conserva la estimación de T elevado a d más uno. Sólo los pares agrandan el error. -/
namespace CodexBElErrorDependeDeLosPares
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


theorem paso (x d : ℕ) : peso (d+1) x=peso d x+(iterar d x)%2 := by
  rw [Cota.sumaPeso]
  simp [peso]

theorem peso_le (x d : ℕ) : peso d x≤d := by
  induction d with
  | zero => simp [peso]
  | succ d ih => rw [paso];omega

theorem cota (x d : ℕ) :
    2^d*(iterar d x+1)≤3^peso d x*(x+2^(d-peso d x)) := by
  induction d with
  | zero => simp [iterar,peso]
  | succ d ih =>
    rw [paso,CodexBVisita.paso,pow_succ,mul_assoc]
    by_cases h : iterar d x%2=0
    · have g : 2*(T (iterar d x)+1) = iterar d x+1+1 := by unfold T;split <;> omega
      have t := peso_le x d
      have b : 2^d≤3^peso d x*2^(d-peso d x) := by
        have u := Nat.mul_le_mul_right (2^(d-peso d x))
          (Nat.pow_le_pow_left (by decide : 2≤3) (peso d x))
        rw [←pow_add,Nat.add_sub_of_le t] at u
        exact u
      rw [g,h,add_zero,show d+1-peso d x=d-peso d x+1 by omega,pow_succ]
      convert Nat.add_le_add ih b using 1
      ring
    have g : 2*(T (iterar d x)+1)=3*(iterar d x+1) := by unfold T;split <;> omega
    rw [g,show iterar d x%2=1 by omega,Nat.add_sub_add_right,pow_succ]
    convert Nat.mul_le_mul_left 3 ih using 1 <;> ring

theorem estricto (x d : ℕ) :
    2^d*iterar d x<3^peso d x*(x+2^(d-peso d x)) :=
  (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)).trans_le (cota x d)

theorem ajustada (e : iterar d x = iterar k y) :
    Cotas (razon k (peso d x) d (peso k y)) (razon d (peso k y) k (peso d x))
    x y (2^(d-peso d x)) (2^(k-peso k y)) := by
  have g : Cotas (2^k*3^peso d x) (2^d*3^peso k y) x y (2^(d-peso d x)) (2^(k-peso k y)) := by
    have l := (intervalo x d).1
    have r := estricto x d
    rw [e] at l r
    unfold Cotas
    simp only [mul_assoc]
    constructor
    · apply (Nat.mul_le_mul_left (2^k) l).trans_lt
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left (estricto y k) (by positivity)
    apply (Nat.mul_le_mul_left (2^d) (intervalo y k).1).trans_lt
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left r (by positivity)
  rw [factor k _ d (peso k y),factor d _ k (peso d x),min_comm d k,
    min_comm (peso k y) (peso d x)] at g
  unfold Cotas at *
  simp only [mul_assoc (2^min k d*3^min (peso d x) (peso k y))] at g
  exact ⟨Nat.lt_of_mul_lt_mul_left g.1,Nat.lt_of_mul_lt_mul_left g.2⟩

end CodexBElErrorDependeDeLosPares
#print axioms CodexBElErrorDependeDeLosPares.paso
#print axioms CodexBElErrorDependeDeLosPares.peso_le
#print axioms CodexBElErrorDependeDeLosPares.cota
#print axioms CodexBElErrorDependeDeLosPares.estricto
#print axioms CodexBElErrorDependeDeLosPares.ajustada
