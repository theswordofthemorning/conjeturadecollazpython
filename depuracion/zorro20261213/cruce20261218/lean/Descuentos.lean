import Empates

/-!
  Crédito en dos escalas para pagar los empates. Para el coste del
  desplazamiento real se usa mean_size de Banthia y la prueba de
  Moments.extra_step ampliada a todo s entre 0,99 y 1 (Apache-2.0).
-/
namespace TresPistas
open Fuse Fuse.Linear Fuse.Couple

structure Escala (s t : ℝ) : Prop where
  bajo : 0.99 ≤ s
  paso : s+0.002 ≤ t
  alto : t ≤ 0.996

theorem primera : Escala 0.99 0.994 := by constructor <;> norm_num
theorem segunda : Escala 0.994 0.996 := by constructor <;> norm_num

noncomputable section
variable {s t x : ℝ} {p q : Pt} (h : Escala s t)
include h

theorem rango : 0 < s ∧ s ≤ t ∧ 0 < t ∧ s ≤ 1 ∧ t ≤ 1 := by
  have ⟨a,b,c⟩ := h
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem potencia_lineal (i : ℕ) :
    ((i:ℝ)+6)*s^i ≤ 1000*t^i := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := rango h
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have he := pow_le_pow_left₀ h1.le h2 i
    have he' : s^(i+1) ≤ t^i := by
      exact (pow_le_pow_left₀ h1.le h2 (i+1)).trans (pow_le_pow_of_le_one h3.le h5 (by omega))
    rw [pow_succ] at he'
    linarith only [mul_le_mul_of_nonneg_right ih h1.le,he',
      mul_le_mul_of_nonneg_right h.paso (pow_nonneg h3.le i),pow_nonneg h3.le i]

theorem cruce_potencias (p q : Pt) (b : ℕ) :
    0.99*s^gap (adv b p) (adv b q) ≤ s^gap p q := by
  obtain ⟨hs,_,_,hu,_⟩ := rango h
  refine (mul_le_mul_of_nonneg_right h.bajo (pow_nonneg hs.le _)).trans ?_
  rw [←pow_succ']
  exact pow_le_pow_of_le_one hs.le hu (gap_step p q b).2

def tam (s x : ℝ) (p q : Pt) := s^gap p q*size x p q

theorem costo_tam (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    tam s (root x 0) (adv 0 p) (adv 0 q) + tam s (root x 1) (adv 1 p) (adv 1 q) ≤
      2*tam s x p q + 2*s^gap p q*(3-0.02*size x p q) := by
  have hb (b : ℕ) := mul_le_mul_of_nonneg_right (cruce_potencias h p q b)
    (size_nonneg (root x b) (adv b p) (adv b q))
  have hh := pow_nonneg (rango h).1.le (gap p q)
  have hw := mul_le_mul_of_nonneg_left (mean_size hp hq) hh
  unfold tam
  linarith only [hb 0,hb 1,hh,hw,mul_nonneg hh (size_nonneg x p q)]

omit h in
theorem reloj_le (p q : Pt) : clock p q ≤ 4 + gap p q := by
  have u : ∀ g : ℕ, padicValNat 2 g ≤ g := by
    intro g
    rcases Nat.eq_zero_or_pos g with hz|hz
    · simp [hz]
    have hm := Nat.le_of_dvd hz (pow_padicValNat_dvd : 2 ^ padicValNat 2 g ∣ g)
    exact (Nat.lt_two_pow_self).le.trans hm
  exact (clock_le p q).trans (Nat.add_le_add_left (u _) _)

def tope (t : ℝ) (g : ℕ) := 10000000000*(1-t^g)
def tiempo (s : ℝ) (p q : Pt) := 8*s^gap p q*clock p q
def resguardo (s t : ℝ) (p q : Pt) := tope t (gap p q) + tiempo s p q

theorem limita (p q : Pt) : tiempo s p q ≤ 8000*t^gap p q := by
  unfold tiempo
  have hw := (rango h).1
  have ha : (clock p q:ℝ) ≤ 4+(gap p q:ℝ) := by exact_mod_cast reloj_le p q
  linarith only [mul_le_mul_of_nonneg_left ha (pow_nonneg hw.le (gap p q)),
    potencia_lineal h (gap p q),pow_nonneg hw.le (gap p q)]

theorem curvo (k : ℕ) :
    tope t k + tope t (k+2) + 160000*t^k ≤ 2*tope t (k+1) := by
  have ht := (rango h).2.2.1
  have h1 : (0.004:ℝ)^2 ≤ (1-t)^2 := pow_le_pow_left₀ (by norm_num) (by linarith [h.alto]) 2
  unfold tope
  rw [pow_succ _ (k+1),pow_succ _ k]
  linarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg ht.le k)]

theorem resguardo_pos (p q : Pt) : 0 ≤ resguardo s t p q := by
  obtain ⟨hs,_,ht,_,hu⟩ := rango h
  have he := sub_nonneg.mpr (pow_le_one₀ ht.le hu (n:=gap p q))
  unfold resguardo tope tiempo
  positivity

end
#print axioms potencia_lineal
#print axioms costo_tam
#print axioms reloj_le
#print axioms limita
#print axioms curvo
end TresPistas
