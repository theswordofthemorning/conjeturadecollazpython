import CodexBInversas

/- Codex B · Comparaciones enteras para las dos colas exponenciales.
   Los números se escogieron para separar las tres reservas a mano. -/
namespace CodexBMargenes
open CodexBMomentoSiete
set_option maxHeartbeats 1200000

theorem inversa_entera :
    4*23^1597*32^22244 ≤ (33:ℕ)^22244*15^1597 := by decide +kernel

theorem peso_entero :
    64*701^22400 ≤ (2:ℕ)^22400*63*(351^11216*350^11184) := by decide +kernel

theorem inversa :
    4*(23/15:ℝ)^1597 ≤ base^22244 := by
  unfold base
  rw [div_pow,div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast inversa_entera

theorem peso_real :
    (701:ℝ)^22400 ≤ (2:ℝ)^22400*(63/64)*(351^11216*350^11184) := by
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<64),
    mul_comm _ 64]
  exact_mod_cast peso_entero

theorem reserva (n : ℕ) : 4^n*(23/15:ℝ)^(1597*n) ≤ base^(22244*n) := by
  rw [pow_mul,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) inversa _

theorem binomial (n : ℕ) :
    (701:ℝ)^(22400*n) ≤ (2:ℝ)^(22400*n)*(63/64)^n*(351^(11216*n)*350^(11184*n)) := by
  rw [pow_mul,pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) peso_real _

end CodexBMargenes
#print axioms CodexBMargenes.reserva
#print axioms CodexBMargenes.binomial
