import CodexBAvocetasDosExponenciales

/- Codex B · R694 · Avocetas. Desde la profundidad cincuenta y cuatro sobran más bloques de longitud dos a la parte entera de d entre dos que columnas visibles, incluso reservando el primer bloque. -/
namespace CodexBAvocetasCuadrados
open CodexBAvocetasColumnasVisibles (vistas)
open CodexBAvocetasDosExponenciales (cota)

theorem potencia {n : ℕ} (l : 27≤n) :
    8*34^(2*n)+25^(2*n)<25^(2*n)*2^n := by
  induction n, l using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    rw [Nat.mul_succ,pow_add,pow_add,pow_succ 2,
      show 25^(2*n)*25^2*(2^n*2) = 1250*(25^(2*n)*2^n) by ring]
    omega

theorem compara {d : ℕ} (u : 54≤d) :
    8*34^d+25^d<25^d*2^(d-d/2) := by
  have t := potencia (n:=d/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one d with e|e
  · rw [show 2*(d/2)=d by omega] at t
    rw [show d-d/2=d/2 by omega]
    exact t
  have r (n : ℕ) (b : 27≤n) : 8*34^(2*n+1)+25^(2*n+1)<25^(2*n+1)*2^(n+1) := by
    have g := potencia b
    rw [pow_succ,pow_succ 25,pow_succ 2,
      show 25^(2*n)*25*(2^n*2)=50*(25^(2*n)*2^n) by ring]
    omega
  have h := r (d/2) (by omega)
  rw [show 2*(d/2)+1=d by omega,show d/2+1=d-d/2 by omega] at h
  exact h

theorem pocas {d : ℕ} (u : 54≤d) : (vistas d).card+1<2^(d-d/2) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=25^d)
  rw [mul_add,mul_one]
  exact (Nat.add_le_add_right (cota d) _).trans_lt (compara u)

end CodexBAvocetasCuadrados
#print axioms CodexBAvocetasCuadrados.potencia
#print axioms CodexBAvocetasCuadrados.compara
#print axioms CodexBAvocetasCuadrados.pocas
