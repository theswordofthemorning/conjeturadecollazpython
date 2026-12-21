import PrecioPar

/- Incluso si h es grande, la ventana para el origen del centro no
   necesita crecer con h. En la cota basta el recíproco por paso alto. -/
namespace RelojPar
open Salidas Reinicios
variable {R z L a h B : ℕ} {s : ℚ}

def escala (L B : ℕ) : ℚ := 2^L/(2^16*3^B)
def factor (a : ℕ) : ℚ := 2^16/3^(peso 16 a)
def A (a : ℕ) : ℚ := factor a*((iterar 16 a:ℚ)+1)
def ancho (a R L : ℕ) (s : ℚ) : ℚ :=
  factor a + A a*(s+(L:ℚ)/R)/3

theorem valor (c : sitio a B L h z) : ordenada L z =
    escala L B*factor a*((iterar L z:ℚ)/3^h) := by
  rw [ordenada,c.2.1,pow_add,pow_add,escala,factor]
  field_simp

theorem entre (c : sitio a B L h z) :
    escala L B*(A a-factor a) ≤ ordenada L z ∧ ordenada L z < escala L B*A a := by
  have e : 2^h ≤ 3^h := Nat.pow_le_pow_left (by decide) _
  have d := c.2.2.1
  rw [mul_add,mul_one] at d
  have b : (iterar 16 a:ℚ) ≤ (iterar L z:ℚ)/3^h := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (show 3^h * iterar 16 a ≤ iterar L z by omega)
  have q : (iterar L z:ℚ)/3^h < (iterar 16 a:ℚ)+1 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact_mod_cast c.2.2.2
  have positivo : 0 < escala L B*factor a := by unfold escala factor; positivity
  rw [valor c,A,←mul_assoc,show escala L B*(factor a*((iterar 16 a:ℚ)+1)-factor a) =
    escala L B*factor a*(iterar 16 a:ℚ) by ring]
  exact ⟨mul_le_mul_of_nonneg_left b positivo.le,mul_lt_mul_of_pos_left q positivo⟩

theorem no_negativo (R n z : ℕ) : 0 ≤ cobro R n z := by
  induction n generalizing z with
  | zero => simp [cobro]
  | succ n ih =>
    rw [cobro]
    exact add_nonneg (by unfold precio; split <;> positivity) (ih _)

theorem ventana (r : 0 < R) (c : sitio a B L h z) (e : cobro R L z ≤ s) :
    escala L B*(A a-ancho a R L s) ≤ (z:ℚ) ∧ (z:ℚ) < escala L B*A a := by
  obtain ⟨l,u⟩ := entre c
  have t := coste c.1 r L
  have p := no_negativo R L z
  have d : ordenada L z*(cobro R L z + (L:ℚ)/R) ≤
      escala L B*A a*(s+(L:ℚ)/R) := by
    have v := le_trans (minimo L z) u.le
    exact mul_le_mul u.le (add_le_add_left e _) (by positivity) (le_trans (by positivity) v)
  refine ⟨?_,lt_of_le_of_lt (minimo L z) u⟩
  rw [ancho]
  linarith only [l,t,d]

#print axioms entre
#print axioms ventana
end RelojPar
