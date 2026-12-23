import CodexBCircuitoQueInsiste

/- Codex B · R227. Una vuelta proyectada por mínimos muy altos
   tiene que expandir, para cualquier número de posiciones.
   Sólo se emplean las ocho fórmulas del primer regreso. -/
namespace CodexBErrorDeOchoUnidades
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (fila inicio fin tabla)
open CodexBOchoFilas (U largo impares origen avanza concreta)
open CodexBCircuitoDeMinimos (suma Crece cotas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x n d : ℕ} {f : ℕ → ℕ}
set_option maxHeartbeats 1350000

theorem ocho (p : Sitio x) :
    3^impares x*x ≤ 2^largo x*U x ∧ 2^largo x*U x ≤ 3^impares x*x+8 := by
  obtain ⟨a,k,rfl⟩ := (show ∃ a k, x = inicio a k from ⟨_,_,origen p⟩)
  rw [largo,impares,(concreta a k).1,(avanza a k).1]
  cases a <;> norm_num [tabla,inicio,fin] <;> omega

theorem largo_total (f : ℕ → ℕ) (x n : ℕ) : suma largo f x n≤4*n := by
  induction n with
  | zero => rw [suma]
  | succ n ih =>
    rw [suma]
    have := (CodexBRetornoDeLetras.plazo (f^[n] x)).2
    omega

theorem grande (f : ℕ → ℕ) (x n : ℕ) : 2^suma largo f x n≤16^n := by
  rw [show 16=2^4 by decide,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (largo_total ..)

theorem pasos (h : ∀ i, let z := f^[i] x; Sitio z ∧ f z≤U z) (n : ℕ) :
    2^suma largo f x n*f^[n] x≤3^suma impares f x n*x+16^n := by
  induction n with
  | zero => simp [suma]
  | succ n ih =>
    let z := f^[n] x
    have t : 3^impares z≤3 := by
      have k : impares z≤1 := (CodexBCincoLetras.cotas (fila z)).2.2.1
      exact (Nat.pow_le_pow_right (by decide : 0<3) k).trans (by decide)
    have e := (Nat.mul_le_mul_left (2^largo z) (h n).2).trans (ocho (h n).1).2
    have a := Nat.mul_le_mul_left (2^suma largo f x n) e
    have b := Nat.mul_le_mul_left (3^impares z) ih
    have c := Nat.mul_le_mul_right (16^n) t
    have v := Nat.mul_le_mul_right 8 (grande f x n)
    rw [suma,suma,Function.iterate_succ_apply',pow_add,pow_add,pow_succ]
    change 2^suma largo f x n*2^largo z*f z≤3^suma impares f x n*3^impares z*x+16^n*16
    change 2^suma largo f x n*(2^largo z*f z)≤2^suma largo f x n*(3^impares z*z+8) at a
    change 3^impares z*(2^suma largo f x n*z)≤3^impares z*(3^suma impares f x n*x+16^n) at b
    nlinarith only [a,b,c,v,show 0≤16^n by positivity]

theorem circuito (h : ∀ i, let z := f^[i] x; Sitio z ∧ f z≤U z)
    (a : 0<d) (k : 16^d<x) (u : f^[d] x=x) : Crece f x d := by
  have t := pasos h d
  rw [u] at t
  have e := CodexBDenominadorDelDibujo.distintos (a.trans_le (cotas f x d).1)
    (suma impares f x d)
  refine (lt_or_gt_of_ne e).resolve_right ?_
  intro o
  have b := Nat.mul_le_mul_right x (show 3^suma impares f x d+1 ≤ 2^suma largo f x d from o)
  rw [add_mul,one_mul] at b
  omega

end CodexBErrorDeOchoUnidades
#print axioms CodexBErrorDeOchoUnidades.ocho
#print axioms CodexBErrorDeOchoUnidades.largo_total
#print axioms CodexBErrorDeOchoUnidades.pasos
#print axioms CodexBErrorDeOchoUnidades.circuito

