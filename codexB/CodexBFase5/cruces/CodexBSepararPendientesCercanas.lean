import CodexBLaDesigualdadDeDosRecorridos

/- Codex B · R596. Una discrepancia entre dos pendientes enteras acota la escala de cualquier encuentro accidental. -/
namespace CodexBSepararPendientesCercanas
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
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L M U r s q p c e f K R J W D A B C F G : ℕ} {P : ℕ → Prop}
set_option maxHeartbeats 2350000


theorem mayor (h : Cotas A B x y u v) (g : B*C<A) (l : y≤C*x+F) :
    x<B*(F+v) := by
  have p := Nat.mul_le_mul_right x (show B*C+1≤A by omega)
  have q := Nat.mul_le_mul_left B (show y+v≤C*x+(F+v) by omega)
  have t := p.trans_lt (h.1.trans_le q)
  rw [add_mul,one_mul,mul_add B (C*x),mul_assoc B C] at t
  omega

theorem menor (h : Cotas A B x y u v) (g : A<B*C) (l : C*x≤y+F) :
    x<B*(F+C*u) := by
  have p := Nat.mul_le_mul_right x (show A+1≤B*C by omega)
  have q := Nat.mul_le_mul_left B l
  have z := Nat.mul_le_mul_right u g.le
  rw [add_mul,one_mul,mul_assoc B C] at p
  rw [mul_add] at q
  rw [mul_assoc] at z
  have t := h.2
  rw [mul_add] at t ⊢
  omega

theorem diferencia (h : Cotas A B x y u v) (g : A≠B*C)
    (l : y≤C*x+F) (r : C*x≤y+F) (a : u≤U) (b : v≤U) (c : 0<C) :
    x<B*(F+C*U) := by
  rcases lt_or_gt_of_ne g with f|f
  · exact (menor h f r).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left C a) _))
  exact (mayor h f l).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (b.trans (Nat.le_mul_of_pos_left _ c)) _))

theorem sentido (h : Cotas A B x y u v) (l : u≤x) (f : 2*x≤y) : B<A := by
  by_contra! g
  have s := Nat.mul_le_mul g (show x+u≤y by omega)
  exact h.2.not_ge s

theorem denominador (h : razon d b k a<razon k a d b) :
    razon d b k a≤2^(max (d-k) (k-d)) := by
  rcases le_total b a with f|f
  · rw [razon,Nat.sub_eq_zero_of_le f,pow_zero,mul_one]
    exact Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  unfold razon at h ⊢
  rw [Nat.sub_eq_zero_of_le f,pow_zero,mul_one] at h
  exact h.le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end CodexBSepararPendientesCercanas
#print axioms CodexBSepararPendientesCercanas.mayor
#print axioms CodexBSepararPendientesCercanas.menor
#print axioms CodexBSepararPendientesCercanas.diferencia
#print axioms CodexBSepararPendientesCercanas.sentido
#print axioms CodexBSepararPendientesCercanas.denominador
