import Uniformes

/-!
  Ratón y Leonas. Precio uniforme de las subfamilias infinitas aún sin
  retirar. No hay un corte superior para el número de bits leídos.
-/
namespace Raices.Escala
open Finset Prefijos

def razon : ℚ := 94/55

theorem positiva : 1 < razon := by norm_num [razon]

set_option exponentiation.threshold 4000
set_option maxHeartbeats 2200000

theorem veinte :
    (2*((1+razon)/2)^20)^149 ≤ razon^(94*20) := by
  have d : (149:ℕ)^2980 ≤ 2^2831*55^1100*94^1880 := by decide +kernel
  have e : (149:ℚ)^2980 ≤ 2^2831*55^1100*94^1880 := by exact_mod_cast d
  rw [show (1+razon)/2=149/110 by norm_num [razon],razon,mul_pow,←pow_mul, div_pow,div_pow]
  rw [show (20:ℕ)*149 = 2980 by decide,show (94:ℕ)*20 = 1880 by decide]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left e (by norm_num : (0:ℚ) ≤ 2^149*55^1880)
  calc
    _ = 2^149*55^1880*(149:ℚ)^2980 := by ac_rfl
    _ ≤ _ := h
    _ = _ := by
      rw [show (110:ℚ)=2*55 by norm_num,mul_pow,
        show (2:ℚ)^2980 = 2^149*2^2831 from pow_add 2 149 2831,
        show (55:ℚ)^2980 = 55^1880*55^1100 from pow_add 55 1880 1100]
      ac_rfl

theorem prefijo : razon^880 ≤ 24^149 := by
  have d : (94:ℕ)^880 ≤ 24^149*55^880 := by decide +kernel
  rw [razon,div_pow,div_le_iff₀ (by positivity)]
  exact_mod_cast d

theorem un_paso : ((1+razon)/2)^149 ≤ razon^94 := by
  have ha : 0 < razon := lt_trans zero_lt_one positiva
  have b := veinte
  rw [mul_pow,←pow_mul,mul_comm 20,pow_mul,pow_mul] at b
  have h := (le_mul_of_one_le_left (by positivity : 0 ≤ (((1+razon)/2)^149)^20)
    (by norm_num : (1:ℚ) ≤ 2^149)).trans b
  exact le_of_pow_le_pow_left₀ (by decide : (20:ℕ)≠0) (by positivity) h

theorem bloques (n k : ℕ) (h : 20*k ≤ n) :
    (2^k*((1+razon)/2)^n)^149 ≤ razon^(94*n) := by
  have hp : 0 < razon := lt_trans zero_lt_one positiva
  have e : n=20*k+(n-20*k) := (Nat.add_sub_of_le h).symm
  let b := (1+razon)/2
  have ht : (2*b^20)^149 ≤ razon^(94*20) := veinte
  have hv : b^149 ≤ razon^94 := un_paso
  calc
    (2^k*((1+razon)/2)^n)^149 = ((2*b^20)^149)^k * (b^149)^(n-20*k) := by
      conv => lhs; arg 1; arg 2; arg 2; rw [e]
      rw [pow_add,←mul_assoc, pow_mul, ←mul_pow,mul_pow _ _ 149,
        ←pow_mul,mul_comm k,pow_mul,←pow_mul b,mul_comm (n-20*k),pow_mul]
    _ ≤ (razon^(94*20))^k * (razon^94)^(n-20*k) :=
      mul_le_mul (pow_le_pow_left₀ (by unfold b; positivity) ht _)
        (pow_le_pow_left₀ (by unfold b; positivity) hv _) (by unfold b; positivity) (by positivity)
    _ = _ := by
      rw [←pow_mul,←pow_mul,←pow_add]
      congr 1
      omega

#print axioms veinte
#print axioms prefijo
#print axioms bloques
end Raices.Escala
