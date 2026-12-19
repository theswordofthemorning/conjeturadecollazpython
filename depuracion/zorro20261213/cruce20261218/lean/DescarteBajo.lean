import Resguardo

/-!
  Mientras la dilatación de la raíz sea al menos 2⁻¹²⁰⁰,
  la expansión máxima de sufijo es a lo sumo 2¹²⁰⁰ veces
  aquella. En el primer cruce toda expansión de sufijo es ≤ 1.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}
open Real
local notation "tr" => (2^1200:ℕ)
local notation "tope" => (414854:ℕ)
local notation "bits" => (17056:ℕ)
variable {f : Ficha} {I J : Finset Ficha}

def Salvo (r e : ℕ) (A : ℝ) := (3:ℝ)^r*A ≤ 2^e*tr
def Espacio (u B : ℕ) := (tope+1+(2*B+1))*tr≤u
def Baja (r e : ℕ) := 2^e*tr < 3^r

theorem escala_previa (p : Salvo r e A) (j k : ℕ) :
    (3:ℝ)^(r+j)*(2^k*A/3^j) ≤ 2^(e+k)*tr := by
  calc
    _ = (2:ℝ)^k*(3^r*A) := by rw [pow_add];field_simp
    _ ≤ 2^k*(2^e*(tr:ℝ)) := mul_le_mul_of_nonneg_left p (by positivity)
    _ = _ := by rw [pow_add];ring

theorem sigue_alta (p : Salvo r e A) (h : ¬ Baja (r+j) (e+k)) :
    Salvo (r+j) (e+k) (avanza j k A) := by
  rw [Salvo,avanza,mul_max_of_nonneg _ _ (by positivity),mul_one]
  exact max_le (by exact_mod_cast le_of_not_gt h) (escala_previa p j k)

theorem vuelve (p : Salvo r e A) (h : Baja (r+j) (e+k)) : avanza j k A=1 := by
  have hh : (2:ℝ)^(e+k)*tr < 3^(r+j) := by exact_mod_cast h
  rw [avanza]
  exact max_eq_left (le_of_mul_le_mul_left (by rw [mul_one];exact (escala_previa p j k).trans hh.le)
    (by positivity : 0 < (3:ℝ)^(r+j)))

theorem coste_bajo (ht : Trace u x r e) (h : Baja r e) : 2048≤r := by
  by_contra! hl
  have hp : 3^2048 ≤ (2:ℕ)^(2048+1200) := by decide +kernel
  apply h.not_ge
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' hl.le
  rw [hd, pow_add, Nat.add_assoc, pow_add] at hp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^d)
  have hh := Nat.mul_le_mul_right (3^r) (Nat.pow_le_pow_left (by decide : 2≤3) d)
  exact (hh.trans hp).trans (Nat.mul_le_mul_left _ (by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (suficientes ht))))

theorem margen_fisico (h : Nodo u tope H x r e v m A) (p : Salvo r e A)
    (hh : Espacio u B) : A*(2*B+1) ≤ (x:ℝ) := by
  have hu : ((r:ℝ)+1+(2*B+1))*tr≤(u:ℝ) := by
    have hh' : (r+1+(2*B+1))*tr≤u := (Nat.mul_le_mul_right _
      (Nat.add_le_add (Nat.succ_le_succ h.cupo) le_rfl)).trans hh
    exact_mod_cast hh'
  have he := h.tramo.der
  have hr := mul_le_mul_of_nonneg_left hu (by positivity : 0≤(2:ℝ)^e)
  have hp := mul_le_mul_of_nonneg_right p (by positivity : 0≤(r:ℝ)+1+(2*B+1))
  apply le_of_mul_le_mul_left _ (by positivity : 0<(3:ℝ)^r)
  linarith only [he,hr,hp,show 0<(2:ℝ)^e by positivity]

theorem altura_actual (h : Nodo u tope H x r e v m A) (p : Salvo r e A)
    (hh : Espacio u B) : 2*B<x := by
  have he := (le_mul_of_one_le_left (by positivity) h.masa.grande).trans (margen_fisico h p hh)
  exact_mod_cast he

#print axioms sigue_alta
#print axioms vuelve
#print axioms coste_bajo
#print axioms altura_actual

end
end Ratón.Tronco
