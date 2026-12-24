import CodexBAvocetasDosAportesEnSeis

/- Codex B · R753 · Avocetas. En cada peso positivo, la diferencia de orden máximo es uniforme en todas las fases y todos los destinos unidad. -/
namespace CodexBAvocetasLaDiferenciaSuperior
open CodexBAvocetasDiferenciasDeUnConteo
open CodexBAvocetasPeriodoDeUnDestino (periodo)
open CodexBAvocetasDosAportesEnSeis (bloque)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {P W k w : ℕ} {A : ℤ}

theorem vueltas (u : ∀ j y, dif P k w j y=factor y A) (j y s : ℕ) :
    dif P k (w+1) (j+6*s) y=dif P k (w+1) j (2^(6*s)*y)+factor y (2*s*A) := by
  induction s generalizing y with
  | zero => simp [factor]
  | succ s ih =>
    rw [Nat.mul_succ,←add_assoc,bloque u,ih,pow_add,mul_assoc]
    have t : (2^6*y)%3=0 ↔ y%3=0 := by norm_num;omega
    simp only [factor,t,Nat.cast_succ]
    split <;> ring_nf

theorem paso (u : ∀ j y, dif (periodo W) k w j y=factor y A) (l : w+1≤W) (j y : ℕ) :
    dif (periodo W) (k+1) (w+1) j y=factor y (2*3^W*A) := by
  have h := vueltas u j y (3^W)
  change dif (periodo W) k (w+1) (j+periodo W) y=
    dif (periodo W) k (w+1) j (2^periodo W*y)+_ at h
  rw [vuelve l] at h
  rw [siguiente,h]
  push_cast
  ring_nf

theorem superior (l : w≤W) (j y : ℕ) :
    dif (periodo (W+1)) (w+1) (w+1) j y=factor y ((2*3^(W+1))^w*3^W) := by
  induction w generalizing j y with
  | zero => rw [pow_zero,one_mul];exact arranca ..
  | succ w ih =>
    rw [paso (ih (by omega)) (by omega),pow_succ']
    congr 1
    ring_nf

theorem exacta (W j y : ℕ) (t : y%3≠0) :
    dif (periodo (W+1)) (W+1) (W+1) j y=(periodo (W+1):ℤ)^W := by
  rw [superior le_rfl,factor,ite_eq_right t,←mul_pow,periodo]
  push_cast
  ring_nf

end CodexBAvocetasLaDiferenciaSuperior
#print axioms CodexBAvocetasLaDiferenciaSuperior.vueltas
#print axioms CodexBAvocetasLaDiferenciaSuperior.paso
#print axioms CodexBAvocetasLaDiferenciaSuperior.superior
#print axioms CodexBAvocetasLaDiferenciaSuperior.exacta
