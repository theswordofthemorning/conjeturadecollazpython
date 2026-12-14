/- Se reservan seis alturas junto a la duración que queda. Esta reserva
   permite concatenar tanto tramos aislados como parejas de tramos. -/
import FactoresUno
namespace Camaleonas
open Salidas TresUnos Real

variable {h n x s t : ℕ}

theorem unir_ahorro {A B L U K D E F G : ℝ}
    (ha : 0≤A) (hd : 0≤D) (he : 0≤E) (hf : E≤F)
    (hl : L≤K*A) (hc : (K+6)*D≤6*G) (hb : D*B≤G*A)
    (hu : (U+6*B)*E≤7*B*F) :
    (L+U+6*A)*(D*E) ≤ 7*A*(G*F) := by
  have hw : (L+6*A)*D≤6*G*A := by
    linarith only [mul_le_mul_of_nonneg_right hl hd,mul_le_mul_of_nonneg_right hc ha]
  have hp : 0≤7*F-6*E := by linarith
  linarith only [mul_le_mul_of_nonneg_right hw he,mul_le_mul_of_nonneg_left hu hd,
    mul_le_mul_of_nonneg_right hb hp]

theorem alfa_positiva : 0<alfaGiro := by linarith [banda_alfa.1]

theorem comparar_potencias {a b : ℝ} {u v : ℕ} (ha : 0≤a) (hb : 1≤b)
    (hab : a≤b) (huv : u≤v) : a^u≤b^v :=
  (pow_le_pow_left₀ ha hab u).trans (pow_le_pow_right₀ hb huv)

theorem LecturaUno.ancha (c : LecturaUno h n x s) (ht : t≤s)
    (hq : 0<t → 6*(peso h x+t)≤5*h) :
    ((n:ℝ)+6*alturaUno h x)*(13/12:ℝ)^t≤7*alturaUno h x*alfaGiro^s := by
  induction s generalizing t n x with
  | zero =>
    rw [Nat.eq_zero_of_le_zero ht,pow_zero,pow_zero]
    linarith [c.sin_corte]
  | succ s ih =>
    obtain ⟨u,hu,h1,h2,h3,cu⟩ := c.cortar
    have ha := altura_uno_pos c.ancho c.positivo
    have hc := ih cu (show t-1≤s by omega) (by intro; have := hq (by omega); omega)
    have hd : 0≤(13/12:ℝ)^(min t 1) := by positivity
    have he : 0≤(13/12:ℝ)^(t-1) := by positivity
    have hf : (13/12:ℝ)^(t-1)≤alfaGiro^s :=
      comparar_potencias (by norm_num) (by linarith [banda_alfa.1])
        (by linarith [banda_alfa.1]) (by omega)
    have hx : (13/12:ℝ)^(min t 1)≤13/12 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤13/12) (min_le_right t 1)
    have hb : (13/12:ℝ)^(min t 1)*factorUno h (peso h x)≤alfaGiro := by
      by_cases hz : t=0
      · simpa [hz] using factor_uno_superior c.ancho (PasoGiro.longitud_peso h x)
      rw [min_eq_right (by omega : 1≤t),pow_one]
      exact ahorro_ancho c.ancho (by have := hq (by omega); omega)
    have hv : (13/12:ℝ)^(min t 1)*alturaUno h (iterar u x)≤alfaGiro*alturaUno h x := by
      exact (mul_le_mul_of_nonneg_left h2 hd).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hb ha)
    have hz := unir_ahorro ha hd he hf (show (u:ℝ)≤1*alturaUno h x by simpa using h1)
      (by linarith [banda_alfa.1]) hv hc
    rw [←pow_add,show min t 1+(t-1)=t by omega,←pow_succ',
      show (u:ℝ)+((n-u:ℕ):ℝ)=n by exact_mod_cast Nat.add_sub_of_le hu] at hz
    exact hz

#print axioms unir_ahorro
#print axioms LecturaUno.ancha
end Camaleonas
