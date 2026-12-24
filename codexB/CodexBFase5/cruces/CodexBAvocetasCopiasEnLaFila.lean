import CodexBAvocetasTramosQueAlternan

/- Codex B · R673 · Avocetas. El sufijo 011100 repetido conserva en la fila de las V las señales exactas y todas las reuniones ya comprobadas, incluso los falsos positivos. -/
namespace CodexBAvocetasCopiasEnLaFila
open Salidas (iterar)
open CodexBAvocetasFilaDeUves
open CodexBAvocetasQuince (indice)
open CodexBAvocetasCopias (despues conserva)
open CodexBAvocetasPreguntas (numero)
open CodexBTodasLasClasesEnCadaLinea (linea)
attribute [local irreducible] Salidas.T Salidas.iterar

variable {i d k : ℕ}

theorem cabe (t : i<2^d) (r : ℕ) : indice i r<2^(d+6*r) := by
  induction r with
  | zero => simpa only [indice,mul_zero,add_zero] using t
  | succ r ih =>
    rw [indice,Nat.mul_succ,←add_assoc d,pow_add _ _ 6,show (2:ℕ)^6=64 by decide]
    omega

theorem positivo (p : 0 < i) (r : ℕ) : 0 < indice i r := by
  cases r <;> rw [indice] <;> omega

theorem multiplica (d i p r : ℕ) :
    N (d+6*r) (indice i r) p=2^(6*r)*N d i p := by
  induction r with
  | zero => simp [indice]
  | succ r ih =>
    have h : N (d+6*(r+1)) (indice i (r+1)) p=64*N (d+6*r) (indice i r) p := by
      unfold N numero linea
      rw [indice,Nat.mul_succ,←add_assoc d,pow_add _ _ 6]
      ring
    rw [h,ih,Nat.mul_succ,pow_add _ _ 6]
    ring

theorem misma (d i k r : ℕ) :
    Exacta (d+6*r) (indice i r) k ↔ Exacta d i k := by
  rw [Exacta,Exacta,multiplica,multiplica,add_comm d (6*r),add_assoc,add_assoc,
      despues,despues]

theorem hereda (g : Libre d i k) (r : ℕ) : Libre (d+6*r) (indice i r) k := by
  rw [Libre,multiplica,multiplica,add_comm d (6*r),add_assoc]
  exact conserva g _

theorem cita {u v z : ℕ} (f : iterar u (N d i (2*3^k))=z)
    (g : iterar v (N d i (3*3^k))=z) (r : ℕ) :
    iterar (6*r+u) (N (d+6*r) (indice i r) (2*3^k))=z ∧
    iterar (6*r+v) (N (d+6*r) (indice i r) (3*3^k))=z := by
  rw [multiplica,multiplica,despues,despues,f,g]
  exact ⟨rfl,rfl⟩

end CodexBAvocetasCopiasEnLaFila
#print axioms CodexBAvocetasCopiasEnLaFila.cabe
#print axioms CodexBAvocetasCopiasEnLaFila.positivo
#print axioms CodexBAvocetasCopiasEnLaFila.multiplica
#print axioms CodexBAvocetasCopiasEnLaFila.misma
#print axioms CodexBAvocetasCopiasEnLaFila.hereda
#print axioms CodexBAvocetasCopiasEnLaFila.cita
