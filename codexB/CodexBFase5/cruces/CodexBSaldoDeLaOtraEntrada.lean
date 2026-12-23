import CodexBLaOtraEntradaDDE

/- Codex B · R244. La otra rama de la V impone una marca
   de altura que no se deduce de avanzar desde un mínimo
   de la sola trayectoria. -/
namespace CodexBSaldoDeLaOtraEntrada
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (Letra lee)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene tiempo cuenta avanza)
open CodexBSaldoDeLosPrefijos (Desde saldo letra exacta)
open CodexBLaOtraEntradaDDE (DDE Primero doble de_clase)
open CodexBInduccionEnCincoLetras (positivo)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x i : ℕ}
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4000

def alto (s : ℕ) (a u v : Letra) : Bool :=
  if a=.D ∧ u=.D ∧ v=.E then decide (1636<s) else true

theorem techo (p : Desde x) (i : ℕ) :
    (U^[i] x)^1636 ≤ 2^saldo x i*x^1636 := by
  have t := CodexBPendienteDeLosSitios.sube (positivo p.sitio) p.evita (tiempo x i)
  rw [avanza,←show cuenta x i = Reinicios.peso (tiempo x i) x from rfl,
    ←exacta p i,pow_add,mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t (by positivity)

theorem nivel (p : Desde x) (h : 2*x<U^[i] x) : 1636<saldo x i := by
  have a := Nat.pow_lt_pow_left h (by decide : 1636≠0)
  rw [mul_pow] at a
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_mul_lt_mul_right (a.trans_le (techo p i)))

theorem exige (p : Primero x) (e : ¬Identicos x 1) (i : ℕ) :
    alto (saldo x i) (letra x i) (letra x (i+1)) (letra x (i+2))=true := by
  rw [alto]
  split
  next h =>
    have t : DDE (U^[i] x) := by
      unfold letra at h
      rw [Function.iterate_succ_apply' U (i+1),Function.iterate_succ_apply'] at h
      exact h
    exact decide_eq_true (nivel (de_clase p e)
      (doble p (mantiene p.1 i) (CodexBCincoPosiciones.mismo x i) t))
  rfl

end CodexBSaldoDeLaOtraEntrada
#print axioms CodexBSaldoDeLaOtraEntrada.techo
#print axioms CodexBSaldoDeLaOtraEntrada.nivel
#print axioms CodexBSaldoDeLaOtraEntrada.exige

