import CodexBAvocetasUnaSubventanaBinaria

/- Codex B · R836 · Avocetas. Si dos positivos dan respuestas distintas, ningún período P por 3 elevado a W puede funcionar en la ventana fijada, para todo ancho binario suficiente independiente de W. -/
namespace CodexBAvocetasNingunPeriodoConTritosLibres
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

open CodexBAvocetasUnaSubventanaBinaria (elige)
open CodexBAvocetasEscalas (denominador)
open CodexBAvocetasReducirTodoElPeriodo (reduce)
open CodexBTodasLasClasesEnCadaLinea (color linea)

theorem fija (u : Respeta f) (l : Distingue f) (t : 0<P) (r : ℕ) :
    ∃ H, ∀ N≥6*2^H, ¬Periodica f r N P := by
  obtain ⟨x,p,y,q,b⟩ := l
  have g (z : ℕ) := coinciden p q (show 0<3 by decide) (Nat.succ_pos z) t 1 0
  choose J a using g
  obtain ⟨H,c⟩ := denominador J (4*r+1)
  refine ⟨H,fun N v h=>?_⟩
  obtain ⟨d,o,_|z,e,j,s⟩ := elige v r
  · omega
  obtain ⟨i,l,m,n,f₁,f₂,v⟩ := a z d ((c z (by omega)).trans o) 0
  obtain ⟨y₁,y₂⟩ := v 0 le_rfl
  unfold color linea at y₁ y₂
  rw [add_zero,add_comm] at y₁ y₂
  have k : i ≡ l [MOD P] := f₁.trans f₂.symm
  have z₀ := h _ _ (s _ m) (s _ n) (by omega) (by omega) ((k.mul_left 3).add_right 1)
  exact b ((u y₁).trans (z₀.trans (u y₂).symm))

theorem uniforme (u : Respeta f) (l : Distingue f) (t : 0<M) (r : ℕ) :
    ∃ B, ∀ H≥B, ∀ W, ¬Periodica f r (3^W*2^H) (3^W*M) := by
  obtain ⟨h,P,o,e⟩ := Nat.exists_eq_two_pow_mul_odd t.ne'
  have p : 0<P := by by_contra! b;rw [show P=0 by omega,mul_zero] at e;omega
  obtain ⟨k,w,g⟩ := existe r
  obtain ⟨L,a⟩ := fija u l p r
  refine ⟨h+(k+2)+P+L+3,fun H m W b=>?_⟩
  rw [e] at b
  apply a _ _ (reduce u g p (Nat.coprime_two_left.mpr o) (by omega) b)
  have z : 2^(L+3)≤2^(H-h) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at z
  exact (show 6*2^L≤2^(H-h) by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

end CodexBAvocetasNingunPeriodoConTritosLibres
#print axioms CodexBAvocetasNingunPeriodoConTritosLibres.fija
#print axioms CodexBAvocetasNingunPeriodoConTritosLibres.uniforme
