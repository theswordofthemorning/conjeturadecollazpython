import CentroPar
import Mathlib.Tactic.FieldSimp

/- Ordenada corregida y pérdida acumulada. Sólo se cobran las entradas
   impares pequeñas. Las demás tienen una cota por su número de pasos. -/
namespace RelojPar
open Salidas Reinicios
variable {x R z L a h B : ℕ}

def ordenada (n x : ℕ) : ℚ := 2^n*(iterar n x:ℚ)/3^(peso n x)
def precio (R x : ℕ) : ℚ := if x<R ∧ x%2=1 then 1/(x:ℚ) else 0
def cobro (R : ℕ) : ℕ → ℕ → ℚ
  | 0,_ => 0
  | n+1,x => precio R x + cobro R n (T x)

theorem minimo (n x : ℕ) : (x:ℚ) ≤ ordenada n x := by
  rw [ordenada,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast BasesPadres.cota n x

theorem retira (n x : ℕ) :
    ordenada (n+1) x = (2/3^(x%2)) * ordenada n (T x) := by
  rw [ordenada,ordenada,peso,iterar,pow_succ,pow_add]
  field_simp

theorem identidad (x : ℕ) : (2/3^(x%2) : ℚ)*(T x:ℚ)=(x:ℚ)+(↑(x%2):ℚ)/3 := by
  rcases Nat.mod_two_eq_zero_or_one x with b|b
  · have t : 2*(T x:ℚ)=(x:ℚ) := by
      exact_mod_cast (show 2*T x=x by simp [T,b]; omega)
    norm_num [b,t]
  · have t : 2*(T x:ℚ)=3*(x:ℚ)+1 := by
      exact_mod_cast (show 2*T x=3*x+1 by simp [T,b]; omega)
    norm_num [b]
    linarith

theorem paga (p : 0 < x) (r : 0 < R) {b : ℚ} (e : (x:ℚ) ≤ b) :
    (↑(x%2):ℚ) ≤ b*(precio R x+1/(R:ℚ)) := by
  have d : 0 < b := lt_of_lt_of_le (by positivity) e
  rw [precio]
  rcases Nat.mod_two_eq_zero_or_one x with g|g
  · simp [g]
    positivity
  by_cases q : x<R
  · simp only [q,g,↓reduceIte,and_self,Nat.cast_one,mul_add]
    have f : (1:ℚ) ≤ b*(1/(x:ℚ)) := by
      rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
      exact e
    exact le_add_of_le_of_nonneg f (by positivity)
  · simp only [q,g,false_and,↓reduceIte,Nat.cast_one,zero_add]
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact le_trans (by exact_mod_cast Nat.le_of_not_gt q) e

theorem coste (p : 0 < x) (r : 0 < R) (n : ℕ) :
    ordenada n x ≤ (x:ℚ) + ordenada n x*(cobro R n x + (n:ℚ)/R)/3 := by
  induction n generalizing x with
  | zero => simp [cobro,ordenada,iterar,peso]
  | succ n ih =>
    have c := ih (x:=T x) (by unfold T; split <;> omega)
    have f := mul_le_mul_of_nonneg_left c (by positivity : (0:ℚ) ≤ 2/3^(x%2))
    rw [←retira,mul_add,identidad,←mul_div_assoc,←mul_assoc,←retira] at f
    have t := paga p r (minimo (n+1) x)
    rw [cobro,Nat.cast_succ,add_div]
    linarith only [f,t]

#print axioms minimo
#print axioms coste
end RelojPar
