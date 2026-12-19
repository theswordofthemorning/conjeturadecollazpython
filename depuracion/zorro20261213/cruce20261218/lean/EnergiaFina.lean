import Level.Descent.Density.Energy

/-!
  Constantes para n ≥ 92000. Se usa la cota logarítmica original de
  HeadCollision, antes de redondear a 9 log n, y el argumento exponencial
  de Density.Retain de R. Banthia (13d5a773), con punto de corte más bajo.
-/
namespace Capas.Energia
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Five CollatzLocal.Five.LateBands
open CollatzPosDens CollatzPosDens.Level.FixedTime

theorem log_min {x : ℝ} (hx : 92000 ≤ x) : 11 ≤ Real.log x := by
  have h := Real.log_le_log (by norm_num) (show (2:ℝ)^16 ≤ x by linarith)
  rw [Real.log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_gt_d9]

theorem log_inicial : Real.log 92000 ≤ 11.45 := by
  refine (Real.log_le_log (by norm_num) (show (92000:ℝ) ≤ 3^6*2^7 by norm_num)).trans ?_
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9,Real.log_three_lt_d9]

theorem log_cubo {x : ℝ} (hx : 92000 ≤ x) : Real.log x ^ 3 ≤ 0.0164*x := by
  have hp : 0<x := by linarith
  by_cases hsmall : Real.log x ≤ 11.45
  · refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x)) hsmall 3).trans ?_
    linarith
  have hs := Real.add_one_le_exp ((Real.log x-11.45)/3)
  have h : Real.log x ≤ 11.45*Real.exp ((Real.log x-11.45)/3) := by
    linarith
  have he : Real.exp 11.45 ≥ 92000 := (Real.log_le_iff_le_exp (by norm_num)).mp log_inicial
  have hg := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ x)) h 3
  rw [mul_pow,←Real.exp_nat_mul,
    show (↑(3:ℕ):ℝ)*((Real.log x-11.45)/3) = Real.log x-11.45 by ring,
    Real.exp_sub,Real.exp_log hp] at hg
  refine hg.trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hp]

theorem tamano {n : ℕ} (hn : 92000 ≤ n) :
    ((counts n).card : ℝ) ≤ 2.835*Real.sqrt ((n:ℝ)*Real.log n) := by
  have h : (92000:ℝ) ≤ n := by exact_mod_cast hn
  have a := log_min h
  have b : 1000000 ≤ (n:ℝ)*Real.log n :=
    le_trans (by norm_num : (1000000:ℝ) ≤ 92000*11)
      (mul_le_mul h a (by norm_num) (by positivity))
  have x : 1000 ≤ Real.sqrt ((n:ℝ)*Real.log n) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have u : Real.sqrt (2*n*Real.log n) ≤ 1.415*Real.sqrt ((n:ℝ)*Real.log n) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by linarith)]
    linarith only [b]
  have z : (radius n : ℝ) < Real.sqrt (2*n*Real.log n)+1 := Nat.ceil_lt_add_one (by positivity)
  have c : (counts n).card ≤ 2*radius n+1 := by
    rw [counts,Nat.card_Icc,winLo,winHi]
    omega
  have v : ((counts n).card : ℝ) ≤ 2*radius n+1 := by exact_mod_cast c
  linarith only [v,z,x,u]

theorem colision {n : ℕ} (hn : 92000 ≤ n) :
    ∑ d ∈ counts n, residueAvg n (fun y => headDensity n (headLen n) (kept n) d y ^ 2)
      ≤ 8*Real.log n := by
  have h : (92000:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  have ha : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by linarith)
  refine (head_collision_log (head_size n) ha (kept_safe n) (counts n)).trans ?_
  have hden : 0.2616 ≤ 2*headDrift := by linarith only [headDrift_lower]
  have hp : 0 < 8*Real.log n-1 := by linarith only [log_min h]
  change 1 + _ / (2*headDrift) ≤ _
  rw [add_comm, ←le_sub_iff_add_le,div_le_iff₀ (by linarith)]
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  linarith only [Real.log_three_lt_d9,Real.log_two_gt_d9,log_min h,
    mul_le_mul_of_nonneg_left hden hp.le]

#print axioms log_cubo
#print axioms tamano
#print axioms colision
end Capas.Energia
