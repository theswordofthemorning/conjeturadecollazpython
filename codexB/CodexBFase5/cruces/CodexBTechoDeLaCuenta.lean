import CodexBCuentaAmbosSentidos

/- Codex B · Cotas geométricas sin redondeos. -/
namespace CodexBTechoDeLaCuenta
open CodexBRecurrenciaDeUves CodexBPesoFormal
open CodexBCuentaAmbosSentidos CodexBCambioDeBase
open CodexBCuentaEnUnaVuelta (conjunto)

theorem ida (n : ℕ) : secuencia (1:ℕ) n≤117^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [secuencia,pow_zero]
    | 1 => rw [secuencia];decide
    | k+2 =>
      rw [sin_peso]
      calc
        _ ≤ 60*117^(k+1)+6620*117^k :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih (k+1) (by omega)))
            (Nat.mul_le_mul_left _ (ih k (by omega)))
        _ = (60*117+6620)*117^k := by ring
        _ ≤ 117^2*117^k := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

theorem tercios (n : ℕ) : secuencia (1/3:ℚ) (n+2)=
    434/9*secuencia (1/3:ℚ) (n+1)+839816/243*secuencia (1/3:ℚ) n := by
  rw [secuencia,show A (1/3:ℚ)=434/9 by norm_num [A],
    show B (1/3:ℚ)=839816/243 by norm_num [B]]

theorem vuelta (n : ℕ) : secuencia (1/3:ℚ) n≤88^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [secuencia,pow_zero]
    | 1 => rw [secuencia];norm_num [A]
    | k+2 =>
      rw [tercios]
      calc
        _ ≤ (434:ℚ)/9*88^(k+1)+839816/243*88^k := by
          gcongr
          · exact ih _ (by omega)
          · exact ih _ (by omega)
        _ = ((434:ℚ)/9*88+839816/243)*88^k := by ring
        _ ≤ (88:ℚ)^2*88^k := by gcongr;norm_num
        _ = _ := by ring

theorem cotaIda (n k : ℕ) :
    (conjunto (parte n) (binario n k)).card*140^n≤6800*2^(14*n)*k := by
  rw [salida,pow_mul]
  calc
    _ ≤ 6800*117^n*k*140^n := by gcongr;exact ida _
    _ = 6800*(117*140)^n*k := by rw [mul_pow];ring
    _ ≤ _ := by gcongr;decide

theorem cotaVuelta (n k : ℕ) :
    (conjunto (recibe n) (ternario n k)).card*223^n≤6800*3^altura n*k := by
  have l : 9*n≤altura n := by rw [altura];omega
  suffices ((conjunto (recibe n) (ternario n k)).card:ℚ)*223^n≤
      6800*3^altura n*k by exact_mod_cast this
  rw [llegada]
  calc
    _ ≤ (6800:ℚ)*88^n*3^(altura n-9*n)*k*223^n := by gcongr;exact vuelta _
    _ = (6800:ℚ)*(88*223)^n*3^(altura n-9*n)*k := by rw [mul_pow];ring
    _ ≤ (6800:ℚ)*(3^9)^n*3^(altura n-9*n)*k := by gcongr;norm_num
    _ = _ := by rw [←pow_mul,mul_assoc (6800:ℚ),←pow_add,Nat.add_sub_of_le l]

end CodexBTechoDeLaCuenta
#print axioms CodexBTechoDeLaCuenta.ida
#print axioms CodexBTechoDeLaCuenta.tercios
#print axioms CodexBTechoDeLaCuenta.vuelta
#print axioms CodexBTechoDeLaCuenta.cotaIda
#print axioms CodexBTechoDeLaCuenta.cotaVuelta
