import RamaInversa

/-!
  La variable A domina la expansión de todos los sufijos del camino.
  Como la masa de cualquier prefijo es a lo sumo uno, podemos reiniciar
  A en uno incluso tras una contracción.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000

structure Carga (v : ℕ → ℕ) (x : ℕ) (m A : ℝ) : Prop where
  vivo : 0 < m
  total : m ≤ 1
  grande : 1 ≤ A
  peso : m^1250 * A^1127 ≤ (raw v x : ℝ)^1250

theorem Carga.positiva (h : Carga v x m A) : 0 < raw v x := by
  by_contra! hz
  have e : raw v x = 0 := by omega
  have hu := h.peso
  rw [e,Nat.cast_zero,zero_pow (by decide : (1250:ℕ) ≠ 0)] at hu
  have hm := h.vivo
  have ha : 0<A := lt_of_lt_of_le zero_lt_one h.grande
  exact (not_lt_of_ge hu) (by positivity)

def avanza (r e : ℕ) (A : ℝ) := max 1 (2^e*A/3^r)

theorem limite (ha : 1≤A) (he : e≤2) : avanza r e A ≤ 4*A := by
  refine max_le (by linarith only [ha]) ?_
  have h1 : (1:ℝ) ≤ 3^r := one_le_pow₀ (by norm_num)
  have h2 : (2:ℝ)^e ≤ 4 := (pow_le_pow_right₀ (by norm_num) he).trans (by norm_num)
  have hp := zero_le_one.trans ha
  exact (div_le_self (by positivity) h1).trans (mul_le_mul_of_nonneg_right h2 hp)

private theorem cambio {b c X Y f g : ℝ} {p l : ℕ}
    (hm : 0<m) (hq : 0<q) (ha : 1≤A) (hc : 0<c) (hb : 0≤b)
    (hf : 0<f) (hg : 0<g) (hx : 0<X) (hy : 0≤Y)
    (h : m^p*A^l ≤ X^p) (hd : c*X*q ≤ b*Y) (he : b^p*f^l ≤ c^p*g^l) :
    (m*q)^p*(f*A/g)^l ≤ Y^p := by
  have hu : 0<A := zero_lt_one.trans_le ha
  rw [div_pow, ←mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0<(c*X)^p)
  calc
    _ = (c*X*q)^p * f^l * (m^p*A^l) := by simp only [mul_pow];ring
    _ ≤ (b*Y)^p * f^l * X^p := by gcongr
    _ = b^p * f^l * (Y^p * X^p) := by rw [mul_pow];ring
    _ ≤ c^p * g^l * (Y^p * X^p) := by gcongr
    _ = _ := by rw [mul_pow];ring

theorem Carga.asigna {b : ℕ} (h : Carga v x m A) (hq : 0<q) (hq' : q≤1)
    (hf : Factor b r e) (hd : 268435456 * (raw v x:ℝ) * q ≤ b * raw v y) :
    Carga v y (m*q) (avanza r e A) := by
  have hm := h.vivo
  have ht : m*q≤1 := (mul_le_of_le_one_right hm.le hq').trans h.total
  have hx : 0<(raw v x:ℝ) := by exact_mod_cast h.positiva
  have hr : 0<(raw v y:ℝ) :=
    pos_of_mul_pos_right ((by positivity : 0<268435456*(raw v x:ℝ)*q).trans_le hd)
      (Nat.cast_nonneg b)
  refine ⟨mul_pos hm hq,ht,le_max_left _ _,?_⟩
  rcases le_total ((2:ℝ)^e*A/3^r) 1 with hl|hl
  · rw [avanza,max_eq_left hl,one_pow,mul_one]
    have hy : (1:ℝ) ≤ raw v y := by exact_mod_cast (show 0<raw v y by exact_mod_cast hr)
    exact pow_le_pow_left₀ (mul_pos hm hq).le (ht.trans hy) _
  rw [avanza,max_eq_right hl]
  unfold Factor at hf
  exact cambio hm hq h.grande (by norm_num) (Nat.cast_nonneg b)
    (by positivity) (by positivity) hx hr.le h.peso hd (by exact_mod_cast hf)

#print axioms Carga.positiva
#print axioms limite
#print axioms Carga.asigna
end
end Ratón.Tronco
