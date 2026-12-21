import CuatroCuentas

/- Cifras de un recuento de continuaciones, en orden creciente de peso.
   La condición para sumar se comprueba antes de sumar los dos enteros. -/
namespace CifrasVuelta
set_option exponentiation.threshold 400

def base : ℕ := 2^374
theorem positiva : 0 < base := by unfold base; positivity
theorem amplia : 1 < base := by decide

def lee (x w : ℕ) := x / base^w % base
def bajos (j x : ℕ) := x % base^j
def altos (j x : ℕ) := x / base^j * base^j

@[simp] theorem nula (w : ℕ) : lee 0 w = 0 := by simp [lee]

theorem suma {x y : ℕ} (h : ∀ w, lee x w + lee y w < base) (w : ℕ) :
    lee (x+y) w = lee x w + lee y w := by
  have t : (x+y)/base^w = x/base^w + y/base^w := by
    induction w with
    | zero => simp
    | succ w ih =>
      rw [pow_succ, ←Nat.div_div_eq_div_mul,ih,←Nat.div_div_eq_div_mul x,
        ←Nat.div_div_eq_div_mul y]
      exact Nat.add_div_eq_of_add_mod_lt (h w)
  rw [lee,t,Nat.add_mod]
  exact Nat.mod_eq_of_lt (h w)

theorem subir (x w : ℕ) : lee (x/base) w = lee x (w+1) := by
  rw [lee,lee,Nat.div_div_eq_div_mul,pow_succ']

theorem corta (j x w : ℕ) :
    lee (bajos j x) w = if w < j then lee x w else 0 := by
  have p : 0 < base := positiva
  split
  · rename_i h
    rw [lee,bajos,lee,←Nat.mod_mul_right_div_self,←pow_succ,
      Nat.mod_mod_of_dvd x (pow_dvd_pow base h),pow_succ,Nat.mod_mul_right_div_self]
  · rename_i h
    have u : x%base^j < base^w :=
      (Nat.mod_lt _ (pow_pos p _)).trans_le (Nat.pow_le_pow_right p (by omega))
    rw [lee,bajos,Nat.div_eq_of_lt u,Nat.zero_mod]

theorem deja (j x w : ℕ) :
    lee (altos j x) w = if j ≤ w then lee x w else 0 := by
  have p : 0 < base := positiva
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [lee,altos,lee,pow_add,←Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (pow_pos p _),Nat.div_div_eq_div_mul]
  · rename_i h
    have v : base^w*base ∣ x/base^j * base^j := by
      rw [←pow_succ]
      exact dvd_mul_of_dvd_right (pow_dvd_pow base (by omega)) _
    rw [lee,altos,←Nat.mod_mul_right_div_self,Nat.mod_eq_zero_of_dvd v,Nat.zero_div]

def unos : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base * unos n

theorem inicio (n w : ℕ) :
    lee (unos n) w = if w < n then 1 else 0 := by
  induction n generalizing w with
  | zero => simp [unos]
  | succ n ih =>
    cases w with
    | zero =>
      simp only [unos,lee,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt amplia,Nat.zero_lt_succ,↓reduceIte]
    | succ w =>
      rw [unos,←subir,Nat.add_mul_div_left _ _ positiva,Nat.div_eq_of_lt amplia,
        zero_add,ih]
      simp only [Nat.succ_lt_succ_iff]

#print axioms suma
#print axioms corta
#print axioms deja
#print axioms inicio
end CifrasVuelta
