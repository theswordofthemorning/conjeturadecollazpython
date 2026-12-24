import CodexBAvocetasPalabrasCargadas

/- Codex B · R702 · Avocetas. Si una rama temprana encuentra el extremo de otra, debe compensar la pendiente. El número de impares del tramo no puede ser pequeño. -/
namespace CodexBAvocetasDesfase
open Salidas (T iterar)
open Reinicios (peso)
open CodexBPesoDeUnaOrbitaAcotada (aporte)
open CodexBAvocetasPalabrasCargadas (Cargada)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {n z Q x y p q : ℕ}

theorem arriba (n x : ℕ) : 2^n*iterar n x≤3^peso n x*(x+2^n) := by
  induction n generalizing x with
  | zero => simp [iterar,peso]
  | succ n ih =>
    rw [iterar,peso,pow_succ',pow_add]
    apply le_trans (show 2*2^n*iterar n (T x)≤2*(3^peso n (T x)*(T x+2^n)) from
      by rw [mul_assoc];exact Nat.mul_le_mul_left _ (ih _))
    rw [mul_left_comm,mul_comm (3^(x%2)),mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_add,aporte,mul_add]
    rcases Nat.mod_two_eq_zero_or_one x with l|l
    · rw [l,pow_zero];omega
    have := Nat.two_pow_pos n
    rw [l,pow_one];omega

theorem carga (a : x≤2*y) (l : 2^n≤y) (e : iterar n x=y) : Cargada n x := by
  have b := arriba n x
  rw [e] at b
  unfold Cargada
  apply Nat.le_of_mul_le_mul_right (c:=y) _ ((Nat.two_pow_pos n).trans_le l)
  exact b.trans ((Nat.mul_le_mul_left _ (show x+2^n≤3*y by omega)).trans (le_of_eq (by ring)))

theorem distinto (b : 2≤n) (t : 0<p) (r : p≤3) (q u : ℕ) : 3^u*p≠2^n*q := by
  intro h
  have d : 2^n ∣ 3^u*p := by rw [h]; exact dvd_mul_right _ _
  have c := ((Nat.coprime_two_left.mpr (show Odd (3:ℕ) by decide)).pow_left n).pow_right u
  have m := Nat.le_of_dvd t (c.dvd_of_dvd_mul_left d)
  have f := Nat.pow_le_pow_right (by decide : 0<2) b
  omega

theorem necesaria (a : p≤3) (b : 2≤q) (t : 2^n≤2*Q)
    (e : iterar n (z+Q*p)=z+Q*q) : Cargada n (z+Q*p) := by
  have u := Nat.mul_le_mul_left Q a
  have v := Nat.mul_le_mul_left Q b
  exact carga (by omega) (by omega) e

end CodexBAvocetasDesfase
#print axioms CodexBAvocetasDesfase.arriba
#print axioms CodexBAvocetasDesfase.carga
#print axioms CodexBAvocetasDesfase.distinto
#print axioms CodexBAvocetasDesfase.necesaria
