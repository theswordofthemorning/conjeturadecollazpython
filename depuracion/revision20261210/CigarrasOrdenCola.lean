import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CigarrasCola

/-- Numerador entero de M·G/2, con índices interiores. -/
def verde (m g i : ℤ) : ℤ := min g i * (m - max g i)

theorem ecuacion_verde (m g i : ℤ) :
    2 * verde m g i - verde m (g-1) i - verde m (g+1) i =
      if g=i then m else 0 := by
  rcases lt_trichotomy g i with h | h | h
  · have h₁ : g-1 ≤ i := by omega
    have h₂ : g+1 ≤ i := by omega
    simp only [verde, min_eq_left h.le, max_eq_right h.le, min_eq_left h₁,
      max_eq_right h₁, min_eq_left h₂, max_eq_right h₂, if_neg h.ne]
    ring
  · subst g
    have h₁ : i-1 ≤ i := by omega
    have h₂ : i ≤ i+1 := by omega
    simp only [verde, min_self, max_self, min_eq_left h₁, max_eq_right h₁,
      min_eq_right h₂, max_eq_left h₂, if_true]
    ring
  · have h₁ : i ≤ g-1 := by omega
    have h₂ : i ≤ g+1 := by omega
    simp only [verde, min_eq_right h.le, max_eq_left h.le, min_eq_right h₁,
      max_eq_left h₁, min_eq_right h₂, max_eq_left h₂, if_neg h.ne']
    ring

theorem bordes_verde (m i : ℤ) (hi : 0 ≤ i) (hm : i ≤ m) :
    verde m 0 i = 0 ∧ verde m m i = 0 := by
  simp [verde, min_eq_left hi, max_eq_left hm]

theorem momento_contrae : (1 + Real.sqrt 3) / (2 * Real.sqrt 2) < 1 := by
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h₄ : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  apply (div_lt_one (by positivity)).2
  by_contra! hf
  have hprod := mul_nonneg (sub_nonneg.mpr hf)
    (show (0 : ℝ) ≤ 1 + Real.sqrt 3 + 2 * Real.sqrt 2 by positivity)
  nlinarith

theorem intercepto_cancelado (x p q u v : ℝ) (h : p=q) :
    (p*x+u) - (q*x+v) = u-v := by rw [h]; ring

theorem coste_en_region_grande (b v m : ℝ) (hm : m ≤ v) (hb : 0 ≤ b) :
    (b+v/2)*(b+m) ≤ (b+m/2)*(b+v) := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hm)]

theorem coste_en_region_pequena (b δ k : ℝ) (h : 2*k ≤ b*δ) :
    b*(1-δ)+k ≤ b*(1-δ/2) := by linarith

def paso (x : ℕ) : ℕ := if x % 2 = 0 then x/2 else (3*x+1)/2

theorem par_adyacente (y : ℕ) :
    paso (2*y) = y ∧ paso (2*y+1) = 3*y+2 := by
  unfold paso
  constructor <;> split_ifs <;> omega

theorem dos_grupos (u p : ℤ) :
    (3*p*u - 1) = 3*(p*u-1)+2 := by ring

theorem limite_del_aditivo (b p q : ℕ) (h : b+q ≤ p) :
    (3*b+q) + 2*q ≤ 3*p ∧ b+2*q ≤ 3*p := by omega

theorem cota_entropia : (32:ℕ)^64 < 2^29 * 3^6 * 29^58 := by decide +kernel

theorem reserva_efectiva :
    (28:ℚ)+(167+2+1+50/3)/64 < 31 ∧
    (25/9:ℚ)*(167+2+1+50/3+19*31)+31 < 2200 := by norm_num

theorem conserva_orden (f g : ℕ → ℤ) (k : ℕ) (h₀ : f 0 < g 0)
    (hf : ∀ n, f (n+1) ≤ f n + 1) (hg : ∀ n, g n ≤ g (n+1))
    (evitan : ∀ n ≤ k, f n ≠ g n) : f k < g k := by
  induction k with
  | zero => exact h₀
  | succ n ih =>
    have previo := ih (fun j hj => evitan j (by omega))
    have paso₁ := hf n
    have paso₂ := hg n
    have distintos := evitan (n+1) (by omega)
    omega

theorem cruce_intermedio (a b c : ℕ → ℤ) (k : ℕ)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (fin : a k = c k)
    (ha : ∀ n, a (n+1) ≤ a n + 1) (hb₁ : ∀ n, b n ≤ b (n+1))
    (hb₂ : ∀ n, b (n+1) ≤ b n + 1) (hc : ∀ n, c n ≤ c (n+1)) :
    ∃ j ≤ k, a j = b j ∨ b j = c j := by
  by_contra! h
  have ab := conserva_orden a b k hab ha hb₁ (fun j hj => (h j hj).1)
  have bc := conserva_orden b c k hbc hb₂ hc (fun j hj => (h j hj).2)
  omega

theorem doble_par (y : ℕ) :
    paso (paso (4*y+2)) = 3*y+2 ∧ paso (paso (12*y+8)) = 3*y+2 := by
  unfold paso
  constructor <;> split_ifs <;> omega

theorem triangulos_desde_pares (y : ℕ) :
    paso (9*(2*y)+2) = 9*paso (2*y)+1 ∧
    paso (9*(2*y+1)+2)+1 = 9*paso (2*y+1) := by
  unfold paso
  constructor <;> split_ifs <;> omega

theorem altura_con_cuatro : (9:ℕ)^24 > 16*8^24 := by decide +kernel

def recorrido : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x, 0)
  | n+1, x => let (y,s) := recorrido n x; (paso y, s+y%2)

theorem prefijo_del_hueco : let v := 3^7 * 3911
    v % (2^14) = 909 ∧ recorrido 14 (v-5) = (14096,3) ∧
    recorrido 14 (v-1) = (14096,3) ∧ recorrido 14 (v/3-1) = (14096,4) ∧
    recorrido 14 (v/9-1) = (42287,6) ∧ recorrido 14 (v/27-1) = (42287,7) ∧
    recorrido 14 (v/81-1) = (14096,7) ∧ recorrido 14 (v/243-1) = (14096,8) ∧
    3*14096 = 42287+1 := by decide +kernel

theorem altura_del_hueco : (9:ℕ)^83 > 2^14*8^83 := by decide +kernel

theorem incrementos_de_tres_bits (a b c : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (b-a)*(c-b) ≤ 0 := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)

theorem producto_de_desfases (p q a b c : ℤ) :
    (p+(b-a))*(q+(c-b)) - p*q =
      p*(c-b) + q*(b-a) + (b-a)*(c-b) := by ring

theorem paridades_del_hijo (t q : ℤ) :
    let d := 2*t+1
    let p := 4*q+3
    ((3*d+1)/2 - (d-p)/2) % 2 = 1 := by
  dsimp
  omega

theorem hijos_desde_impar (t q : ℤ) :
    let d := 2*t+1
    let p := 8*q+1
    ((3*d+1)/2 - 3*((d-p)/2)) % 4 = 2 := by
  dsimp
  omega

theorem fraccion_microscopica : (13:ℚ)/6 < (4 * (1-63/100))^2 := by norm_num

end CigarrasCola

#print axioms CigarrasCola.ecuacion_verde
#print axioms CigarrasCola.bordes_verde
#print axioms CigarrasCola.momento_contrae
#print axioms CigarrasCola.intercepto_cancelado
#print axioms CigarrasCola.coste_en_region_grande
#print axioms CigarrasCola.coste_en_region_pequena
#print axioms CigarrasCola.par_adyacente
#print axioms CigarrasCola.dos_grupos

#print axioms CigarrasCola.limite_del_aditivo
#print axioms CigarrasCola.cota_entropia

#print axioms CigarrasCola.reserva_efectiva

#print axioms CigarrasCola.conserva_orden
#print axioms CigarrasCola.cruce_intermedio

#print axioms CigarrasCola.doble_par
#print axioms CigarrasCola.triangulos_desde_pares
#print axioms CigarrasCola.altura_con_cuatro

#print axioms CigarrasCola.prefijo_del_hueco
#print axioms CigarrasCola.altura_del_hueco

#print axioms CigarrasCola.incrementos_de_tres_bits
#print axioms CigarrasCola.producto_de_desfases

#print axioms CigarrasCola.paridades_del_hijo
#print axioms CigarrasCola.fraccion_microscopica

#print axioms CigarrasCola.hijos_desde_impar
