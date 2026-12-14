/- La estimación exponencial para una referencia firmada no nula
   después de desplazarla en una unidad. -/
namespace AlcanceDoce

theorem incompatible (b k : Nat) (h : 0 < b) :
    3^b * 2^(3*b+k) < 3^(3*b+k) := by
  rw [Nat.pow_add, Nat.pow_add 3, Nat.pow_mul, Nat.pow_mul,
      ← Nat.mul_assoc, ← Nat.mul_pow]
  have h1 : (3*2^3)^b < (3^3)^b :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have h2 : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by exact Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ h2)

theorem lineal (r a n e : Nat) (ha : 10*r+30 ≤ a) (hn : a ≤ n + 3*r)
    (he : e ≤ r+6) : 3^(r+1+e) * 2^(n-e) < 3^(n-e) := by
  have h := incompatible (r+1+e) (n-e-3*(r+1+e)) (by omega)
  rw [show 3*(r+1+e)+(n-e-3*(r+1+e)) = n-e by omega] at h
  exact h

/-- Cotas para |w+1| en una palabra inversa. p cuenta impares, e duplicaciones. -/
inductive Cota (z : Nat) : Nat → Nat → Nat → Prop where
  | inicio : Cota z 0 0 z
  | impar {p e x y} : Cota z p e x → 3*y = 2*x → Cota z (p+1) e y
  | par {p e x y} : Cota z p e x → y ≤ 3*x → Cota z p (e+1) y

theorem producto {z p e w : Nat} (h : Cota z p e w) :
    3^p*w ≤ z*3^e*2^p := by
  induction h with
  | inicio => simp
  | @impar p e x y _ h ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, h, Nat.mul_left_comm (3^p) 2,
        Nat.pow_succ', Nat.mul_left_comm (z*3^e) 2]
    exact Nat.mul_le_mul_left 2 ih
  | @par p e x y _ h ih =>
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_left_comm (3^p) 3, Nat.pow_succ', Nat.mul_left_comm z 3,
        Nat.mul_assoc 3]
    exact Nat.mul_le_mul_left 3 ih

theorem referencia {z p e w : Nat} (h : Cota z p e w) (r a : Nat)
    (ha : 10*r+30 ≤ a) (hn : a ≤ p + e + 3*r) (he : e ≤ r+6)
    (hz : z ≤ 3^(r+1)) : w = 0 := by
  have hl := lineal r a (p+e) e ha hn he
  rw [Nat.add_sub_cancel, Nat.pow_add 3 (r+1)] at hl
  have hp := Nat.lt_of_le_of_lt (Nat.le_trans (producto h)
    (Nat.mul_le_mul_right (2^p) (Nat.mul_le_mul_right (3^e) hz))) hl
  by_cases hw : w = 0
  · exact hw
  · have ht := Nat.mul_le_mul_left (3^p) (show 1 ≤ w by omega)
    rw [Nat.mul_one] at ht
    omega

end AlcanceDoce
#print axioms AlcanceDoce.lineal
#print axioms AlcanceDoce.referencia
