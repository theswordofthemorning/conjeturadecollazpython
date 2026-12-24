import CodexBAvocetasReducirTodoElPeriodo

/- Codex B · R835 · Avocetas. Cada ventana de escala arbitraria suficientemente grande contiene una ventana binaria en la progresión tres por i más uno. Sólo hacen falta finitos prefijos. -/
namespace CodexBAvocetasUnaSubventanaBinaria
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasColumnas (Respeta Invariantes Distingue)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasEliminacion (Tabla lee)
open CodexBAvocetasCuatroPorImpar (ceros)
open CodexBLasCuatroEscalasDelPuente (variable_grande)
open CodexBLosDosExtremosDeLaDireccion (resto coinciden)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasUnSaltoQueVuelveAlIntervalo
variable {r k w b c Z N M P i j : ℕ} {f : Fila}

open CodexBAvocetasElMargenDelSalto
open CodexBAvocetasUnTritoMenosDePeriodo (Periodica quita)
variable {W H A B d h : ℕ}

open CodexBUnaFranjaParaTodosLosPrefijos (Ventana)

theorem escala (t : 6*2^H≤N) : ∃ d≥H, 6*2^d≤N ∧ N<12*2^d := by
  have a : 2^H≤N/6 := by omega
  have g : 0<2^H := by positivity
  have u := Nat.pow_log_le_self 2 (show N/6≠0 by omega)
  have b := Nat.lt_pow_succ_log_self (by decide : 1<2) (N/6)
  rw [pow_succ] at b
  exact ⟨_,Nat.le_log_of_pow_le (by decide) a,by omega,by omega⟩

theorem dentro (l : 6*2^d≤N) (z : N<12*2^d) (r : ℕ) :
    ∃ b, 0<b ∧ b≤4*r+1 ∧ ∀ i, Ventana b d i → Dentro r N (3*i+1) := by
  let a := N*r/(3*2^d)
  have x : 0<3*2^d := by positivity
  have v : 3*2^d*a≤N*r := Nat.mul_div_le ..
  have t : N*r<3*2^d*(a+1) := Nat.lt_mul_div_succ _ x
  have c : a≤4*r := by
    apply Nat.le_of_mul_le_mul_left _ x
    apply v.trans
    exact (Nat.mul_le_mul_right r z.le).trans_eq (by ring)
  refine ⟨a+1,Nat.succ_pos a,Nat.succ_le_succ c,fun i h=>?_⟩
  unfold Dentro
  unfold Ventana at h
  rw [Nat.mul_succ] at h
  ring_nf at h v t ⊢
  omega

theorem elige (t : 6*2^H≤N) (r : ℕ) :
    ∃ d≥H, ∃ b, 0<b ∧ b≤4*r+1 ∧ ∀ i, Ventana b d i → Dentro r N (3*i+1) := by
  obtain ⟨d,l,u,v⟩ := escala t
  exact ⟨_,l,dentro u v r⟩

end CodexBAvocetasUnaSubventanaBinaria
#print axioms CodexBAvocetasUnaSubventanaBinaria.escala
#print axioms CodexBAvocetasUnaSubventanaBinaria.dentro
#print axioms CodexBAvocetasUnaSubventanaBinaria.elige
