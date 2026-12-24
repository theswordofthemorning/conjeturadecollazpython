import CodexBAvocetasUnaExcepcionFijaDePrueba

/- Codex B · R947 · Avocetas. Se apaga el bit en 2^i·3^j cuando i+j es impar y supera K. La fila pasa todo el prefijo hasta K, respeta el intercambio de 2 por 3 y alterna en las potencias de tres desde K+1. -/
namespace CodexBAvocetasUnaFilaQueAlternaEnLasPotencias
open CodexBAvocetasUnaFilaConDosEscalas (h identidad primera)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasUnaVueltaEnLosRestosUno (impar_D)
open CodexBAvocetasLaEleccionDeCincoBits (potencia)
variable {f g : Fila} {K x y r i j k n m D : ℕ}

open CodexBAvocetasUnaSegundaLeyDeLaFila (Primera Segunda Prefijo reales Fijo Central consecutivas)

def Oscura (K x : ℕ) := ∃ i j : ℕ, 2^i*3^j=x ∧ K < i+j ∧ (i+j)%2=1

def alterna (K : ℕ) : Fila := fun x=>!(decide (∃ i≤x, ∃ j≤x,
  2^i*3^j=x ∧ K < i+j ∧ (i+j)%2=1))

theorem talla (i j : ℕ) : i+j<2^i*3^j := by
  have h := Nat.lt_pow_self (by decide : 1<2) (n:=i+j)
  rw [pow_add] at h
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem lee (K x : ℕ) : alterna K x=false ↔ Oscura K x := by
  simp only [alterna,Bool.not_eq_false',decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,j,_,h⟩
    exact ⟨i,j,h⟩
  rintro ⟨i,j,rfl,p⟩
  have := talla i j
  exact ⟨i,by omega,j,by omega,rfl,p⟩

theorem correcta (K : ℕ) : Prefijo K (alterna K) := by
  intro x _ c
  by_contra h
  have v := Bool.eq_false_iff.mpr h
  obtain ⟨i,j,rfl,h,_⟩ := (lee ..).mp v
  have := talla i j
  omega

theorem no_tres (i : ℕ) : 2^i%3≠0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ];omega

theorem traslado (K x : ℕ) : Oscura K (2*x) ↔ Oscura K (3*x) := by
  constructor
  · rintro ⟨i,j,r,h,b⟩
    cases i with
    | zero =>
      rw [pow_zero,one_mul] at r
      have := impar_D j
      omega
    | succ i =>
      rw [pow_succ',mul_assoc] at r
      have e := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) r
      exact ⟨i,j+1,by rw [←e];ring,by omega,by omega⟩
  rintro ⟨i,j,r,h,b⟩
  cases j with
  | zero =>
    rw [pow_zero,mul_one] at r
    have := no_tres i
    omega
  | succ j =>
    rw [pow_succ',mul_left_comm] at r
    have e := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) r
    exact ⟨i+1,j,by rw [←e];ring,by omega,by omega⟩

theorem primera (K : ℕ) : Primera (alterna K) := by
  intro x _
  have e := (lee K (2*x)).trans ((traslado K x).trans (lee K (3*x)).symm)
  cases a : alterna K (2*x) <;> cases b : alterna K (3*x) <;> simp_all

theorem tres (K n : ℕ) : alterna K (3^n)=false ↔ K<n ∧ n%2=1 := by
  rw [lee]
  constructor
  · rintro ⟨i,j,r,h,b⟩
    cases i with
    | zero =>
      rw [pow_zero,one_mul] at r
      have v := Nat.pow_right_injective (by decide : 1<3) r
      omega
    | succ i =>
      rw [pow_succ',mul_assoc] at r
      have := impar_D n
      omega
  rintro ⟨h,b⟩
  exact ⟨0,n,by simp,by omega,by omega⟩

theorem central (K : ℕ) : Central (alterna K) := by
  refine ⟨K+1,fun n l=>?_⟩
  rw [consecutivas (primera K)]
  intro t
  have a := tres K n
  rw [t,tres] at a
  omega

end CodexBAvocetasUnaFilaQueAlternaEnLasPotencias
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.talla
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.lee
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.correcta
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.no_tres
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.traslado
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.primera
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.tres
#print axioms CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.central
