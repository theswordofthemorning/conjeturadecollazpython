import CodexBElIntervaloDeDoceEnteros

/- Codex B · R401. Los doce enteros dejan cuatro continuaciones y éstas leen exactamente cuatro residuos del viajero. -/
namespace CodexBCuatroEstadosTrasLaContraccion
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa cero uno parte prolonga abre corta prueba unico)
open CodexBLaUnicaFraccionDeUnMapa (escala divide inicio escala_total mismo cruza resto pega)
open CodexBElIntervaloDeDoceEnteros (den Cabe rango absorbe dentro atrapa)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

theorem avanza (l : 0≤p) (h : p≤11) (e : Lee x 55 p 1 r) :
    (p=0 ∧ r=0 ∧ x%2=0) ∨ (p=3 ∧ r=8 ∧ x%2=1) ∨
    (p=8 ∧ r=3 ∧ x%2=0) ∨ (p=11 ∧ r=11 ∧ x%2=1) := by
  rw [uno] at e
  rcases Nat.mod_two_eq_zero_or_one x with b|b <;> rw [b] at e <;> norm_num at e <;>
    interval_cases p <;> omega

theorem par (e : x%2=0) (g : T x ≡ y [MOD 2^m]) :
    x ≡ 2*y [MOD 2^(m+1)] := by
  have t := g.mul_left' 2
  rw [pow_succ']
  rwa [show 2*T x=x by unfold T;split <;> omega] at t

theorem impar (g : 2*y=3*z+1) (e : x%2=1) (t : T x ≡ y [MOD 2^m]) :
    x ≡ z [MOD 2^(m+1)] := by
  have w := t.mul_left' 2
  rw [show 2*T x=3*x+1 by unfold T;split <;> omega,g,←pow_succ'] at w
  have c := Nat.Coprime.pow_left (m+1) (by decide : Nat.Coprime 2 3)
  exact Nat.ModEq.cancel_left_of_coprime c (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) w)

theorem todos_impares (e : x%2=1) (t : T x+1 ≡ 0 [MOD 2^m]) :
    x+1 ≡ 0 [MOD 2^(m+1)] := by
  have w := t.mul_left' 2
  rw [show 2*(T x+1)=3*(x+1) by unfold T;split <;> omega,
    show 2*0=3*0 by decide,←pow_succ'] at w
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow_left (m+1) (by decide : Nat.Coprime 2 3)) w

theorem decodifica (l : 0≤p) (h : p≤11) (e : Admite x 55 p n) :
    (p=0 → x ≡ 0 [MOD 2^n]) ∧ (p=3 → x ≡ 1 [MOD 2^n]) ∧
    (p=8 → x ≡ 2 [MOD 2^n]) ∧ (p=11 → x+1 ≡ 0 [MOD 2^n]) := by
  induction n generalizing x p with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ n ih =>
    rw [add_comm n] at e
    obtain ⟨s,g⟩ := e
    obtain ⟨r,w,t⟩ := abre g
    have k : Admite (T x) 55 r n := ⟨s,by simpa [iterar] using t⟩
    rcases avanza l h w with ⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩|⟨rfl,rfl,b⟩
    · simpa using par b ((ih (by decide) (by decide) k).1 rfl)
    · simpa using impar (z:=1) (by decide) b ((ih (by decide) (by decide) k).2.2.1 rfl)
    · simpa using par b ((ih (by decide) (by decide) k).2.1 rfl)
    · simpa using todos_impares b ((ih (by decide) (by decide) k).2.2.2 rfl)

end CodexBCuatroEstadosTrasLaContraccion
#print axioms CodexBCuatroEstadosTrasLaContraccion.avanza
#print axioms CodexBCuatroEstadosTrasLaContraccion.par
#print axioms CodexBCuatroEstadosTrasLaContraccion.impar
#print axioms CodexBCuatroEstadosTrasLaContraccion.todos_impares
#print axioms CodexBCuatroEstadosTrasLaContraccion.decodifica
