import Reinicios

/-! Dos fracciones vecinas dan una separación uniforme entre cualesquiera
dos precios 3^w / 2^j con relojes j < 8917. No se usan logaritmos reales. -/
namespace Brecha
set_option exponentiation.threshold 9000

def Orden (j w k e : Nat) :=
  665*k+1054*w ≤ 665*j+1054*e ∧ 4961*k+7863*w ≤ 4961*j+7863*e

theorem vecino₁ : 24000*3^4961 ≤ 23999*2^7863 := by decide +kernel
theorem vecino₂ : 24000*2^1054 ≤ 23999*3^665 := by decide +kernel

theorem signo {j w k e : Nat} (hj : j < 8917) (hk : k < 8917) :
    Orden j w k e ∨ Orden k e j w := by
  unfold Orden
  omega

theorem potencia {x y : Nat} (u : 24000*x ≤ 23999*y) (n : Nat) (h : 0<n) :
    24000*x^n ≤ 23999*y^n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have v := Nat.pow_le_pow_left (show x≤y by omega) a
  rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul u v

theorem producto {a b : Nat} (h : 0 < a ∨ 0 < b) :
    24000*((3^4961)^a*(2^1054)^b) ≤ 23999*((2^7863)^a*(3^665)^b) := by
  rcases h with h|h
  · have v := Nat.pow_le_pow_left (show 2^1054 ≤ 3^665 by decide +kernel) b
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul (potencia vecino₁ a h) v
  · have v := Nat.pow_le_pow_left (show 3^4961 ≤ 2^7863 by decide +kernel) a
    rw [Nat.mul_left_comm 24000,Nat.mul_left_comm 23999]
    exact Nat.mul_le_mul v (potencia vecino₂ b h)

theorem estricta {j w k e : Nat} (u : Orden j w k e) (d : w ≠ e ∨ j ≠ k) :
    24000*(3^w*2^k) ≤ 23999*(3^e*2^j) := by
  unfold Orden at u
  let a := 665*j+1054*e-(665*k+1054*w)
  let b := 4961*j+7863*e-(4961*k+7863*w)
  have x : w+665*b = e+4961*a := by dsimp [a,b]; omega
  have y : k+7863*a = j+1054*b := by dsimp [a,b]; omega
  have h : 0<a ∨ 0<b := by omega
  have p := producto h
  have cambio : (3^w*2^k)*((2^7863)^a*(3^665)^b) =
      (3^e*2^j)*((3^4961)^a*(2^1054)^b) := by
    simp only [← Nat.pow_mul]
    calc
      _ = (3^w*3^(665*b))*(2^k*2^(7863*a)) := by ac_rfl
      _ = (3^e*3^(4961*a))*(2^j*2^(1054*b)) := by
        simp only [← Nat.pow_add,x,y]
      _ = _ := by ac_rfl
  have q := Nat.mul_le_mul_left (3^e*2^j) p
  rw [Nat.mul_left_comm _ 24000,Nat.mul_left_comm _ 23999,← cambio,
      ← Nat.mul_assoc 24000 (3^w*2^k),← Nat.mul_assoc 23999 (3^e*2^j)] at q
  exact Nat.le_of_mul_le_mul_right q
    (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (Nat.pow_pos (by decide))))

theorem gap {j w k e : Nat} (hj : j < 8917) (hk : k < 8917)
    (h : 3^w*2^k < 3^e*2^j) :
    24000*(3^w*2^k) ≤ 23999*(3^e*2^j) := by
  have d : w≠e ∨ j≠k := by
    by_cases g : w=e
    · exact Or.inr fun i => by rw [g,i] at h; exact Nat.lt_irrefl _ h
    · exact Or.inl g
  rcases signo (w:=w) (e:=e) hj hk with u|u
  · exact estricta u d
  · have r := estricta u (by omega)
    omega

#print axioms signo
#print axioms gap
end Brecha
