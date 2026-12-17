/- Techo entero de exponente 28/25 y límites de su octava. -/
import PresupuestoDoble
namespace OctavaDoble
set_option exponentiation.threshold 2048
open PresupuestoDoble PesoUmbral
variable {X M h n a b : Nat} {P : Nat → Prop}

theorem primero (u : P n) : ∃ k, P k ∧ ∀ i, i<k → ¬P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : ∃ i, i<n ∧ P i
    · obtain ⟨i,t,p⟩ := g
      exact ih i t p
    exact ⟨n,u,fun i t p => g ⟨i,t,p⟩⟩

theorem techo (X : Nat) : ∃ M, M^25≤X^28 ∧ X^28<(M+1)^25 := by
  have u : X^28<(X^28+1)^25 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_self_pow (by decide : 25≠0) _)
  obtain ⟨v,c,t⟩ := primero (P:=fun i => X^28<i^25) u
  cases v with
  | zero => exact False.elim (Nat.not_lt_zero _ c)
  | succ v => exact ⟨v,Nat.le_of_not_lt (t v (by omega)),c⟩

theorem inferior (g : 2^h≤X) (p : X^28<(M+1)^25) :
    X≤M ∧ 2^(28*h/25)≤M := by
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_ge
    intro t
    have v := Nat.pow_le_pow_left t 25
    exact Nat.not_lt.mpr (Nat.le_trans v (Nat.pow_le_pow_right
      (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) g) (by decide))) p
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_not_ge
  intro t
  apply Nat.not_lt.mpr _ p
  calc
    _ ≤ (2^(28*h/25))^25 := Nat.pow_le_pow_left t 25
    _ ≤ (2^h)^28 := by
      rw [← Nat.pow_mul,← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left g _

theorem superior (g : X<2^(h+1)) (p : M^25≤X^28) :
    9*(M+1)≤2*2^(ancho h) := by
  let v := (28*(h+1)+24)/25
  have t : M<2^v := by
    apply Nat.lt_of_not_ge
    intro e
    apply Nat.not_lt.mpr _ (Nat.pow_lt_pow_left g (by decide : 28≠0))
    calc
      _ ≤ (2^v)^25 := by
        rw [← Nat.pow_mul,← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by unfold v; omega)
      _ ≤ M^25 := Nat.pow_le_pow_left e _
      _ ≤ _ := p
  change 9*(M+1)≤2*2^(v+3)
  rw [Nat.pow_add]
  omega

theorem dos_tres (p : 2^a≤3^b) : 971*a≤1539*b := by
  have t := Nat.pow_le_pow_left (Nat.le_of_lt MargenesCaida.pendiente.1) a
  have u := Nat.pow_le_pow_left p 1539
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 1539] at t
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm b 1539] at u
  apply Nat.le_of_not_lt
  intro g
  exact Nat.not_lt.mpr (Nat.le_trans t u) (Nat.pow_lt_pow_right (by decide) g)

theorem tres_dos (p : 3^a≤2^b) : 1054*a≤665*b := by
  have t := Nat.pow_le_pow_left (Nat.le_of_lt MargenesCaida.pendiente.2.1) a
  have u := Nat.pow_le_pow_left p 665
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 665] at t
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm b 665] at u
  apply Nat.le_of_not_lt
  intro g
  exact Nat.not_lt.mpr (Nat.le_trans t u) (Nat.pow_lt_pow_right (by decide) g)

end OctavaDoble
#print axioms OctavaDoble.techo
#print axioms OctavaDoble.inferior
#print axioms OctavaDoble.superior
#print axioms OctavaDoble.dos_tres
#print axioms OctavaDoble.tres_dos
