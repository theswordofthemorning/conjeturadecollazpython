import CodexBDesfaseV

/- Codex B · El término aditivo en un paso impar financia el
   incremento del logaritmo de la altura dividido por el precio. -/
namespace CodexBLogPrecio
open Salidas Reinicios CodexBDesfaseV CodexBRecordPrecio Real Finset
variable {x y i j n : ℕ}

noncomputable def rho (x j : ℕ) := log ((3:ℝ)^peso j x) - log ((2:ℝ)^j)
noncomputable def saldo (x j : ℕ) := log (iterar j x)-rho x j

theorem menor (h : ¬Mayor x i j) : rho x j≤rho x i := by
  have g : (2:ℝ)^i*3^peso j x≤(2:ℝ)^j*3^peso i x := by
    exact_mod_cast (le_of_not_gt h : 2^i*3^peso j x≤2^j*3^peso i x)
  have f := Real.log_le_log (by positivity) g
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at f
  unfold rho
  linarith only [f]

theorem paso (x j : ℕ) :
    rho x (j+1)=rho x j + log ((3:ℝ)^(iterar j x%2)) - log 2 := by
  unfold rho
  rw [Cota.sumaPeso,pow_add,pow_succ, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp [peso]
  ring

theorem razon (p : 0<y) :
    0≤ log (T y)-log y-log ((3:ℝ)^(y%2))+log 2 ∧
    log (T y)-log y-log ((3:ℝ)^(y%2))+log 2≤1/(3*y) := by
  have a : 0<(T y:ℝ) := by exact_mod_cast (BasesPadres.positivo 1 y p : 0<T y)
  let r := (2:ℝ)*T y/(3^(y%2)*y)
  have v : 0<r := by unfold r;positivity
  have e : (3:ℝ)^(y%2)*y+↑(y%2)=2*T y := by exact_mod_cast PrecioCamino.primer y
  have u : 1≤r := by
    unfold r
    rw [le_div_iff₀ (by positivity),one_mul,←e]
    exact le_add_of_nonneg_right (by positivity)
  have l : r-1≤1/(3*y) := by
    unfold r
    rw [←e]
    rcases show y%2=0 ∨ y%2=1 by omega with h|h
    · rw [h,Nat.cast_zero,add_zero,div_self (by positivity),sub_self]
      positivity
    rw [h,Nat.cast_one,pow_one,add_div,div_self (by positivity)]
    linarith
  have h : log r=log (T y)-log y-log ((3:ℝ)^(y%2))+log 2 := by
    unfold r
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  rw [←h]
  exact ⟨log_nonneg u,(log_le_sub_one_of_pos v).trans l⟩

theorem sube (p : 0<x) (j : ℕ) :
    saldo x j≤saldo x (j+1) ∧
    saldo x (j+1)-saldo x j≤1/(3*(iterar j x:ℝ)) := by
  have g := razon (BasesPadres.positivo j _ p)
  unfold saldo
  rw [paso,CodexBVisita.paso]
  constructor <;> linarith only [g.1,g.2]

theorem total (p : 0<x) (n : ℕ) :
    saldo x n-log x ≤ ∑ i∈range n, 1/(3*(iterar i x:ℝ)) := by
  induction n with
  | zero => simp [saldo,rho,iterar,peso]
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih,(sube p n).2]

end CodexBLogPrecio

#print axioms CodexBLogPrecio.menor
#print axioms CodexBLogPrecio.sube
#print axioms CodexBLogPrecio.total
