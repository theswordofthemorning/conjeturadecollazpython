import VicunasMenores
import Mathlib.Tactic.NormNum

namespace VicunasTritLibre

/-- Una subprogresión del resto 7 mod 12 recibe al menor exactamente en el origen. -/
theorem encuentro_en_31 (t : ℕ) :
    27+96*t < 31+108*t ∧ (27+96*t)%24 = 3 ∧
    VicunasMenores.I 3 (27+96*t) = 31+108*t := by
  have p : VicunasMenores.T (27+96*t) = 41+144*t := by
    unfold VicunasMenores.T
    split <;> omega
  have q : VicunasMenores.T (41+144*t) = 62+216*t := by
    unfold VicunasMenores.T
    split <;> omega
  have s : VicunasMenores.T (62+216*t) = 31+108*t := by
    unfold VicunasMenores.T
    split <;> omega
  exact ⟨by omega, by omega, by simp [VicunasMenores.I, p, q, s]⟩

/-- La vuelta de las distancias normalizadas se puede iterar sin error acumulado. -/
theorem traslacion (F : ℕ → ℤ) (i p : ℕ) (a : ℤ)
    (paso : ∀ n ≥ i, F (n+p) = F n + a) (n : ℕ) (hn : n≥i) (k : ℕ) :
    F (n+k*p) = F n + (k:ℤ)*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, paso (n+k*p) (by omega), ih]
    push_cast
    ring

/-- El presupuesto de pares certificado produce una ganancia estrictamente menor que uno. -/
theorem pendiente_menor (m e : ℕ) (he : 6*e ≤ 7*m+30) :
    (2^(2*m+9+e))^6 < (3^(2*m+9))^6 := by
  have h₁ : 6*(2*m+9+e) ≤ 19*m+84 := by omega
  have h₂ : (2^19:ℕ)^m ≤ (3^12:ℕ)^m := Nat.pow_le_pow_left (by norm_num) m
  have h₃ : (2:ℕ)^84 < 3^54 := by decide
  rw [← pow_mul, ← pow_mul]
  calc
    (2:ℕ)^((2*m+9+e)*6) ≤ 2^(19*m+84) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^19)^m*2^84 := by rw [pow_add, pow_mul]
    _ ≤ (3^12)^m*2^84 := Nat.mul_le_mul_right _ h₂
    _ < (3^12)^m*3^54 := Nat.mul_lt_mul_of_pos_left h₃ (by positivity)
    _ = 3^((2*m+9)*6) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega

/-- Toda vuelta positiva con un factor impar de corrección conserva al menos ese factor. -/
theorem correccion_en_una_vuelta (u w b q : ℚ) (hq : 0 ≤ q)
    (hu : 0 < u) (hub : u ≤ b) (hw : 1 ≤ w) :
    1 + q/(3*b) ≤ w*(1+q/(3*u)) := by
  have uno : q/(3*b) ≤ q/(3*u) :=
    div_le_div_of_nonneg_left hq (by positivity) (by linarith)
  have pos : 0 ≤ 1+q/(3*u) := by linarith [div_nonneg hq (show (0:ℚ) ≤ 3*u by linarith)]
  calc 1 + q/(3*b) ≤ 1+q/(3*u) := by linarith
       _ ≤ w*(1+q/(3*u)) := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) pos]

end VicunasTritLibre

#print axioms VicunasTritLibre.traslacion
#print axioms VicunasTritLibre.encuentro_en_31
#print axioms VicunasTritLibre.pendiente_menor
#print axioms VicunasTritLibre.correccion_en_una_vuelta
