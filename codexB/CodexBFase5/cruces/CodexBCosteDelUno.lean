import CodexBCartaEntera
import CodexBLogaritmosDelMapa
import Mathlib.Tactic.FieldSimp

/- Codex B · Cada +1 se cobra una vez y sólo en el brazo que
   podría invertir el orden de las pendientes. -/
namespace CodexBCosteDelUno
open Real
open Salidas (iterar T sumar)
open Reinicios (peso)
attribute [local irreducible] T iterar peso
variable {m y z s t x : ℕ}
set_option maxHeartbeats 2200000

def Suelo (m x : ℕ) := ∀ y i j, iterar j y = iterar i x → m≤y
noncomputable def angulo (s p : ℕ) := (s:ℝ)*log 2-(p:ℝ)*log 3
noncomputable def altura (s y : ℕ) := angulo s (peso s y)

theorem baja (h : Suelo m x) (e : iterar t y = iterar s x) :
    Suelo m y := by
  intro u i j a
  apply h u (s+i) (j+t)
  rw [sumar,sumar,a,←sumar,add_comm i t,sumar,e]

theorem primero (h : Suelo m x) : m≤x := h x 0 0 rfl

theorem avance (h : Suelo m x) (j : ℕ) : Suelo m (iterar j x) :=
  baja h (show iterar 0 (iterar j x) = iterar j x by rw [iterar])

theorem impar (f : 0<m) (h : m≤y) :
    log (3*y+1:ℝ)-log 3-log y ≤ 1/(3*m:ℝ) := by
  have u : 0<y := by omega
  have p := log_le_sub_one_of_pos (show (0:ℝ)<(3*y+1)/(3*y) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at p
  have v : ((3:ℝ)*y+1)/(3*y)-1=1/(3*y) := by field_simp;ring
  rw [v] at p
  have b := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num)
    (by positivity : (0:ℝ)<3*m) (by exact_mod_cast Nat.mul_le_mul_left 3 h : (3:ℝ)*m≤3*y)
  linarith

theorem paso (p : 0<m) (h : m≤y) :
    log y - log (T y) ≤ angulo 1 (y%2) ∧
    angulo 1 (y%2) ≤ log y - log (T y)+(↑(y%2):ℝ)/(3*m) := by
  have u : 0<y := by omega
  have v := BasesPadres.positivo 1 y u
  rw [iterar,iterar] at v
  rcases Nat.mod_two_eq_zero_or_one y with e|e
  · have q : (2:ℝ)*T y=y := by exact_mod_cast (show 2*T y=y by rw [T];split <;> omega)
    have b := congrArg log q
    rw [log_mul (by positivity) (by positivity)] at b
    rw [e,angulo]
    norm_num
    constructor <;> linarith
  have q : (2:ℝ)*T y=3*y+1 := by
    exact_mod_cast (show 2*T y=3*y+1 by rw [T];split <;> omega)
  have b := congrArg log q
  rw [log_mul (by positivity) (by positivity)] at b
  have r := log_le_log (show (0:ℝ)<3*y by positivity)
    (show (3:ℝ)*y≤3*y+1 by linarith)
  rw [log_mul (by positivity) (by positivity)] at r
  rw [e,angulo]
  push_cast
  constructor <;> linarith [impar p h]

theorem coste (p : 0<m) (h : Suelo m y) (s : ℕ) :
    log y-log (iterar s y) ≤ altura s y ∧
    altura s y ≤ log y-log (iterar s y)+(peso s y:ℝ)/(3*m) := by
  induction s generalizing y with
  | zero => simp [altura,angulo,iterar,peso]
  | succ s ih =>
    have l : Suelo m (T y) := by simpa only [iterar] using avance h 1
    obtain ⟨a,b⟩ := ih l
    obtain ⟨c,d⟩ := paso p (primero h)
    have f : altura (s+1) y = angulo 1 (y%2)+altura s (T y) := by
      unfold altura angulo
      rw [peso]
      push_cast
      ring
    rw [f,iterar,peso,Nat.cast_add,add_div]
    constructor <;> linarith

theorem cobra (p : 0<m) (h : Suelo m y) (g : Suelo m z) (a : y≤z)
    (v : iterar s y = iterar t z) :
    3*(m:ℝ)*(altura s y-altura t z)≤peso s y := by
  have u : 0<y := lt_of_lt_of_le p (primero h)
  have b := (coste p h s).2
  rw [v] at b
  have r := log_le_log (show (0:ℝ)<y by positivity) (show (y:ℝ)≤z by exact_mod_cast a)
  rw [mul_comm,←le_div_iff₀ (by positivity : (0:ℝ)<3*m)]
  linarith [(coste p g t).1]

end CodexBCosteDelUno
#print axioms CodexBCosteDelUno.baja
#print axioms CodexBCosteDelUno.impar
#print axioms CodexBCosteDelUno.paso
#print axioms CodexBCosteDelUno.coste
#print axioms CodexBCosteDelUno.cobra
