/- Para anchos menores que 6t, t parejas bastan para ahorrar 13/12.
   Con t² parejas el ahorro se acumula t veces. -/
import AcumularUno
namespace Camaleonas
open Salidas TresUnos Real

variable {x h n s k t : ℕ}

theorem alfa_cuadrado : 9/4≤alfaGiro^2 := by
  nlinarith [banda_alfa.1]

theorem LecturaUno.parejas (c : LecturaUno h n x (2*k)) :
    ((n:ℝ)+6*alturaUno h x)*(ahorroPar h)^k≤7*alturaUno h x*alfaGiro^(2*k) := by
  induction k generalizing x n with
  | zero =>
    rw [Nat.mul_zero] at c ⊢
    rw [pow_zero,pow_zero]
    linarith [c.sin_corte]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega] at c
    obtain ⟨u,hu,h1,h2,h3,cu⟩ := c.cortar
    obtain ⟨v,hv,h4,h5,_,cv⟩ := cu.cortar
    have ha := altura_uno_pos c.ancho c.positivo
    obtain ⟨hd',ht⟩ := ahorro_banda c.ancho
    have hd : 0≤ahorroPar h := by linarith
    have he := pow_nonneg hd k
    have hf : (ahorroPar h)^k≤alfaGiro^(2*k) :=
      comparar_potencias hd (by linarith [banda_alfa.1]) (by linarith [banda_alfa.1]) (by omega)
    have hs := factor_uno_superior c.ancho (PasoGiro.longitud_peso h x)
    have hl : (u:ℝ)+v≤3*alturaUno h x := by
      have hh := mul_le_mul_of_nonneg_right (hs.trans banda_alfa.2) ha
      linarith
    have hc : (3+6)*ahorroPar h≤6*alfaGiro^2 := by linarith [alfa_cuadrado]
    have hb : ahorroPar h*alturaUno h (iterar v (iterar u x))≤alfaGiro^2*alturaUno h x := by
      have ht' := ahorro_pareja c.ancho (PasoGiro.longitud_peso h x)
        (PasoGiro.longitud_peso h (iterar u x)) (by omega)
      have hi := h5.trans (mul_le_mul_of_nonneg_left h2
        (show 0≤factorUno h (peso h (iterar u x)) by linarith [factor_uno_inferior h (peso h (iterar u x))]))
      have hy := mul_le_mul_of_nonneg_left hi hd
      exact hy.trans (by convert mul_le_mul_of_nonneg_right ht' ha using 1; ring)
    have hz := unir_ahorro ha hd he hf hl hc hb (ih cv)
    rw [←pow_add,←pow_succ',show 2+2*k=2*(k+1) by omega,
      show (u:ℝ)+v+((n-u-v:ℕ):ℝ)=n by exact_mod_cast (show u+v+(n-u-v)=n by omega)] at hz
    exact hz

theorem ahorro_bloques (hh : 0<h) (ht : h≤6*t) (hk : t*t≤k) :
    (13/12:ℝ)^t≤(ahorroPar h)^k := by
  have hb : (13/12:ℝ)≤(ahorroPar h)^t := by
    unfold ahorroPar
    have hp : 0<(2:ℝ)*h := by positivity
    apply le_trans _ (one_add_mul_le_pow (by linarith [one_div_pos.mpr hp] : -(2:ℝ)≤1/(2*h)) t)
    rw [←div_eq_mul_one_div]
    have hd : (1:ℝ)/12≤t/(2*h) := by
      rw [le_div_iff₀ hp]
      linarith [show (h:ℝ)≤6*t by exact_mod_cast ht]
    linarith
  apply (pow_le_pow_left₀ (by norm_num) hb t).trans
  rw [←pow_mul]
  exact pow_le_pow_right₀ (ahorro_banda hh).1 hk

theorem LecturaUno.ambos (c : LecturaUno h n x (2*k)) (hm : iterar h x≤x)
    (hk : t*t≤k) :
    (n:ℝ)*(13/12:ℝ)^t≤7*alturaUno h x*alfaGiro^(2*k) := by
  have hp := altura_uno_pos c.ancho c.positivo
  have hn : (n:ℝ)≤n+6*alturaUno h x := by linarith
  by_cases ht : h≤6*t
  · exact (mul_le_mul hn (ahorro_bloques c.ancho ht hk) (by positivity)
      (by positivity)).trans c.parejas
  have he := peso_desde_minimo c.positivo hm
  have hw : t≤t*t := by nlinarith
  exact (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ)≤(13/12:ℝ)^t)).trans
    (c.ancha (by omega) (by intro; omega))

#print axioms LecturaUno.parejas
#print axioms ahorro_bloques
#print axioms LecturaUno.ambos
end Camaleonas
