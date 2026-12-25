import CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto

/- Codex B · R2107 · Avocetas. En una progresión de paso potencia
de dos se puede elegir una sola de las continuaciones ternarias
para anteponer una racha de entradas impares de largo prescrito. -/
namespace CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasLasPrimerasImagenesMaximas (salida)

variable {m b n : ℕ}

theorem ajuste (n a m : ℕ) : ∃q<3^m, 3^m ∣ n+2^a*q := by
  have p : 0<3^m := by positivity
  have co : Nat.Coprime (2^a) (3^m) := Nat.Coprime.pow a m (by decide)
  obtain ⟨x,f,g⟩ := Nat.chineseRemainder co n 0
  let y := x+2^a*3^m*n
  have l : n≤y := (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a*3^m)).trans
    (Nat.le_add_left ..)
  have e : n≡y [MOD 2^a] := f.symm.trans (by
    unfold y
    rw [Nat.ModEq,mul_assoc,Nat.add_mul_mod_self_left])
  have s : y≡0 [MOD 3^m] := by
    unfold y
    rw [mul_comm (2^a),mul_assoc,Nat.ModEq,Nat.add_mul_mod_self_left]
    exact g
  obtain ⟨q,t⟩ := (Nat.modEq_iff_dvd' l).mp e
  have v : n+2^a*q=y := by omega
  have z : q%3^m≡q [MOD 3^m] := Nat.mod_mod _ _
  refine ⟨q%3^m,Nat.mod_lt _ p,Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact ((z.mul_left _).add_left n).trans (v.symm ▸ s)

theorem todos_impares (e : n+1=2^m*b) : peso m n=m := by
  induction m generalizing n b with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',mul_assoc] at e
    have h : T n+1=2^m*(3*b) := by
      rw [mul_left_comm,T]
      split <;> omega
    have g := ih h
    rw [show m+1=1+m by omega,Cota.sumaPeso]
    change peso 1 n + peso m (T n)=1+m
    have w : peso 1 n=1 := by simp only [peso];omega
    rw [w,g]

theorem racha (c a m : ℕ) (l : 0<m) :
    ∃q<3^m,∃y, 0<y ∧ iterar m y=c+2^a*q ∧ peso m y=m := by
  obtain ⟨q,t,b,h⟩ := ajuste (c+1) a m
  have p : 0<b := by
    by_contra! r
    rw [show b=0 by omega,mul_zero] at h
    omega
  have w : 2≤2^m*b :=
    (show 2^1≤2^m from Nat.pow_le_pow_right (by decide) l).trans
      (Nat.le_mul_of_pos_right _ p)
  have v : 2^m*b-1+1=2^m*b := by omega
  have g := salida v
  exact ⟨q,t,2^m*b-1,by omega,by omega,todos_impares v⟩

end CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida
#print axioms CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida.ajuste
#print axioms CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida.todos_impares
#print axioms CodexBAvocetasUnaContinuacionTernariaDaLaRachaElegida.racha
