import CodexBCircuitoQueInsiste

/- Codex B · R195. DD puntúa dos y DAD puntúa uno.
   El ajuste en las fronteras del tramo está entre cero y cuatro.
   Las ventanas pueden superponerse. -/
namespace CodexBDosDibujosDeAscenso
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (Letra Fila tabla fila lee tipo)
open CodexBOchoFilas (U largo impares)
open CodexBPalabrasDeCincoLetras (tiempo cuenta pasos avanza mantiene)
open CodexBRetornoDeLetras (sitio datos)
open CodexBInduccionEnCincoLetras (positivo peso)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x n k : ℕ}
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 4000

def valor (a b : Letra) : ℕ :=
  if a=.D then 2 else if a=.E then 4 else if a=.A ∧ b=.D then 0 else 1

def puntos (a b c : Letra) : ℕ :=
  if a=.D ∧ b=.D then 2 else if a=.D ∧ b=.A ∧ c=.D then 1 else 0

noncomputable def borde (x : ℕ) : ℕ := valor (lee x) (lee (U x))
noncomputable def marca (x : ℕ) : ℕ := puntos (lee x) (lee (U x)) (lee (U (U x)))
noncomputable def total (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => marca x+total (U x) n

theorem maximo (x : ℕ) : borde x≤4 := by
  have e : ∀ a b, valor a b≤4 := by decide +kernel
  exact e _ _

theorem tabla_corta : ∀ (f : Fila) (b c : Letra), (tabla f).fin=tipo b →
    2+3*(tabla f).unos+valor (tabla f).letra b ≤
      3*(tabla f).pasos+puntos (tabla f).letra b c+valor b c := by decide +kernel

theorem paso (p : Sitio x) :
    2+3*impares x+borde x ≤ 3*largo x+marca x+borde (U x) := by
  have h := tabla_corta _ _ (lee (U (U x))) (datos p).2
  rw [(datos p).1] at h
  exact h

theorem dibujo (p : Sitio x) (n : ℕ) :
    2*n+3*cuenta x n+borde x ≤ 3*tiempo x n+total x n+borde (U^[n] x) := by
  induction n generalizing x with
  | zero => simp only [cuenta,tiempo,Reinicios.peso,total,Function.iterate_zero_apply];omega
  | succ n ih =>
    have h := ih (sitio p)
    have a := paso p
    rw [tiempo,pasos p,total,Function.iterate_succ_apply]
    omega

theorem balanza (p : Sitio x) (e : ¬Identicos x 1) (h : x≤2^k*U^[n] x) :
    1636*tiempo x n≤2593*cuenta x n+1636*k := by
  have t := CodexBPendienteDeLosSitios.sube (positivo p) e (tiempo x n)
  rw [avanza] at t
  have v := t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 1636))
  rw [mul_pow,←pow_mul,mul_comm k,←mul_assoc,←pow_add] at v
  have s := positivo (mantiene p n)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_mul_le_mul_right v (by positivity))

theorem frecuencia (p : Sitio x) (e : ¬Identicos x 1) (h : x≤2^k*U^[n] x) :
    401*n+2871*(n-cuenta x n)+1636*borde x ≤
      1636*(total x n+borde (U^[n] x)+3*k) := by
  have t := dibujo p n
  have r := balanza p e h
  have a := peso p n
  omega

theorem desde_abajo (p : Sitio x) (e : ¬Identicos x 1) (h : x≤U^[n] x) :
    401*n+2871*(n-cuenta x n) ≤ 1636*(total x n+4) := by
  have a := frecuencia p e (k:=0) (n:=n) (by simpa)
  have r := maximo (U^[n] x)
  omega

theorem todo_tramo (p : Sitio x) (e : ¬Identicos x 1) (l : x≤2^k) (n : ℕ) :
    401*n+2871*(n-cuenta x n) ≤ 1636*(total x n+4+3*k) := by
  have a := frecuencia p e (n:=n) (k:=k) (l.trans (Nat.le_mul_of_pos_right _ (positivo (mantiene p n))))
  have r := maximo (U^[n] x)
  omega

end CodexBDosDibujosDeAscenso
#print axioms CodexBDosDibujosDeAscenso.tabla_corta
#print axioms CodexBDosDibujosDeAscenso.dibujo
#print axioms CodexBDosDibujosDeAscenso.balanza
#print axioms CodexBDosDibujosDeAscenso.frecuencia
#print axioms CodexBDosDibujosDeAscenso.desde_abajo
#print axioms CodexBDosDibujosDeAscenso.todo_tramo
