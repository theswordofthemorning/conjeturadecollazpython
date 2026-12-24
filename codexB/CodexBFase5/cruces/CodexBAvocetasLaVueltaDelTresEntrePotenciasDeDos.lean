import CodexBAvocetasUnRepresentantePorResiduo

/- Codex B · R1090 · Avocetas. La potencia de tres vuelve a uno con un período de dos elevado a t menos dos. A la vuelta siguiente gana exactamente un factor dos. -/
namespace CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der toca)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasLosImparesDelBorde (fila mas)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasUnRepresentantePorResiduo (representante reuniones)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def vuelta (t : ℕ) := 2^(t-2)

theorem impar (A : 3≤t) : ∃n, 3^vuelta t=1+2^t*(2*n+1) := by
  induction t, A using Nat.le_induction with
  | base => exact ⟨0,rfl⟩
  | succ t g ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+2^(t-2)*(2*n+1)^2,?_⟩
    have r : vuelta (t+1)=vuelta t*2 := by
      unfold vuelta
      rw [show t+1-2=t-2+1 by omega,pow_succ]
    have e : 2^t=2^(t-2)*4 := by
      rw [show (4 : ℕ)=2^2 by rfl,←pow_add,Nat.sub_add_cancel (by omega)]
    rw [r,pow_mul,h,pow_succ 2 t,e]
    ring

theorem vuelve (A : 3≤t) : 3^vuelta t ≡ 1 [MOD 2^t] := by
  obtain ⟨n,h⟩ := impar A
  rw [h,add_comm]
  exact Nat.ModEq.modulus_mul_add

theorem reduce (A : 3≤t) (d : ℕ) : 3^d ≡ 3^(d%vuelta t) [MOD 2^t] := by
  have v := (vuelve A).pow (d/vuelta t)
  rw [one_pow,←pow_mul] at v
  have h := v.mul_left (3^(d%vuelta t))
  rw [←pow_add,Nat.mod_add_div,mul_one] at h
  exact h

theorem fase (A : 3≤t) (g : d ≡ e [MOD vuelta t]) : 3^d ≡ 3^e [MOD 2^t] := by
  change d%vuelta t=e%vuelta t at g
  have f := reduce A d
  rw [g] at f
  exact f.trans (reduce A e).symm

end CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos
#print axioms CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos.impar
#print axioms CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos.vuelve
#print axioms CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos.reduce
#print axioms CodexBAvocetasLaVueltaDelTresEntrePotenciasDeDos.fase
