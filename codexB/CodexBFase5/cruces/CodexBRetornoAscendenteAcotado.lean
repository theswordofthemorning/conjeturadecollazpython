import CodexBMismoDibujoMasArriba

/- Codex B · R235. En cualquier órbita que evita el 1, desde
   el fondo de cada cola hay un regreso más alto al mismo dibujo.
   Para hasta cinco letras se usa una escala fija de 1636. -/
namespace CodexBRetornoAscendenteAcotado
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (tiempo cuenta avanza mantiene cotas)
open CodexBCincoPorCuatro (cantidad)
open CodexBInduccionEnCincoLetras (positivo peso)
open CodexBMismoDibujoMasArriba (Minimo Sube Plazo ascenso)
open CodexBEscalaParaLosRegresos (nivel contrae cae)
open CodexBPresupuestoDeColores (plazo)
open CodexBPendienteDeLosSitios (expande sube)
open IgualdadIdentitaria (Identicos identicos_trans)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x w d b : ℕ}
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 4000

def limite (b : ℕ) := plazo (cantidad b) 1636

theorem sigue (e : ¬Identicos x 1) (n : ℕ) : ¬Identicos (U^[n] x) 1 :=
  fun h=>e (identicos_trans (CodexBCincoPosiciones.mismo x n) h)

theorem corta (p : Sitio x) (e : ¬Identicos x 1)
    (a : 0<d) (k : d<1636) (l : U^[d] x≤x) : nivel 1636 (U^[d] x)<nivel 1636 x := by
  have h : U^[d] x<x := lt_of_le_of_ne l (fun z=>e
    (CodexBCincoPosiciones.corto p ⟨0,d,a,by omega,z⟩))
  have t : 2593*cuenta x d<1636*tiempo x d := by
    by_contra! g
    exact (contrae p h).not_gt (expande (a.trans_le (cotas x d).1) g ((peso p d).trans_lt k))
  have u := sube (positivo p) e (tiempo x d)
  rw [avanza] at u
  apply cae (positivo (mantiene p d))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(2593*cuenta x d))
  rw [←mul_assoc,←pow_succ]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) t)).trans u

theorem cuatro (k : b≤4) : cantidad b<1636 := by
  exact (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide : 0<4) k)).trans_lt (by decide)

theorem desde_abajo (p : Sitio x) (e : ¬Identicos x 1) (k : cantidad b<1636)
    (u : Minimo x) : Plazo x b (limite b) := by
  apply ascenso p u (D:=1636) le_rfl
  exact fun i _ a l _ t=>corta (mantiene p i) (sigue e i) a (l.trans_lt k) t

theorem insiste (p : Sitio w) (e : ¬Identicos w 1) (k : b≤4) (N : ℕ) :
    ∃ n, N≤n ∧ Minimo (U^[n] w) ∧ Plazo (U^[n] w) b (limite b) := by
  obtain ⟨n,a,r⟩ := CodexBSeisArranques.fondo w N
  have g : Minimo (U^[n] w) := by
    intro m
    rw [←Function.iterate_add_apply]
    exact r _ (by omega)
  exact ⟨n,a,g,desde_abajo (mantiene p n) (sigue e n) (cuatro k) g⟩

end CodexBRetornoAscendenteAcotado
#print axioms CodexBRetornoAscendenteAcotado.corta
#print axioms CodexBRetornoAscendenteAcotado.cuatro
#print axioms CodexBRetornoAscendenteAcotado.desde_abajo
#print axioms CodexBRetornoAscendenteAcotado.insiste

