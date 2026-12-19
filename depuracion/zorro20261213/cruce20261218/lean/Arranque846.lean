import RelojTabla
import Level.Count.Header.HeaderBandSeed

/-!
  Se aplica seed114 de Banthia al primer coste autorizado, 846.
  El denominador 1041 da las 90 unidades iniciales de la tabla.
  Las cotas aritméticas se comprueban en control/tabla_inversa.py.
-/
namespace Ratón.Reloj
open CollatzLocal CollatzLocal.Narrow CollatzLocal.Narrow.LiftReplay

set_option exponentiation.threshold 100000
set_option maxRecDepth 8192

variable {G F : Finset ℕ} {s : Chart}

theorem entrada846 (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) :
    Deficit G 600 114 846 90 := by
  have hpow : 1040 ^ 65536 * 2 ^ 90 ≤ 1041 ^ 65536 := by decide +kernel
  intro i hi
  have h := Fold.Header.seed114 (D := 846) le_rfl hg hG i hi
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1041 ^ 65536)
  let a := bad G 600 114 846 i
  let b := 3 ^ (600 + 114 - 1)
  calc
    _ = (1041 * a) ^ 65536 * 2 ^ 90 := by rw [mul_pow, mul_assoc]
    _ ≤ (1040 * b) ^ 65536 * 2 ^ 90 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = (1040 ^ 65536 * 2 ^ 90) * b ^ 65536 := by rw [mul_pow, mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hpow

theorem salida398 (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739)
    (perdida : LiftLoss G F 600 1800 512) (e : s.seed = 90)
    (audit : Audited s 6 182 2610 26083328) (hc : Laws s G 600) (hf : Laws s F 2400) :
    Deficit F 2400 2402 313028 26083328 := by
  have ht : Deficit G 600 (odds 6) 846 s.seed := by
    rw [e, show odds 6 = 114 by decide]
    exact entrada846 hg hG
  have hz : Inicio s G F 6 846 := ⟨by decide, by decide, ht, perdida, hc, hf⟩
  have final := descuento audit hz
  rw [show odds 182 = 2402 by decide, show precio 6 846 182 + 107*2610 = 313028 by decide] at final
  exact final

#print axioms entrada846
#print axioms salida398
end Ratón.Reloj
