/- No hay vuelta supuesta. Basta que las dos fases sigan siendo distintas
   al concluir la comparación. Se admite un número impar de diferencias. -/
import ParejasUno
namespace Camaleonas
open Salidas TresUnos Real

variable {h n x s : ℕ}

theorem LecturaUno.cualquier_saldo (c : LecturaUno h n x s) :
    ((n:ℝ)+6*alturaUno h x)*(ahorroPar h)^(s/2)≤7*alturaUno h x*alfaGiro^s := by
  obtain ⟨k,hk⟩ : ∃ k, s=2*k ∨ s=2*k+1 := ⟨s/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [show 2*k/2=k by omega]
    exact c.parejas
  obtain ⟨u,hu,h1,h2,_,cu⟩ := c.cortar
  have ha := altura_uno_pos c.ancho c.positivo
  obtain ⟨hl,ht⟩ := ahorro_banda c.ancho
  have he : 0≤ahorroPar h := by linarith
  have hf : (ahorroPar h)^k≤alfaGiro^(2*k) :=
    comparar_potencias he (by linarith [banda_alfa.1]) (by linarith [banda_alfa.1]) (by omega)
  have hm := factor_uno_superior c.ancho (PasoGiro.longitud_peso h x)
  have hb : 1*alturaUno h (iterar u x)≤alfaGiro*alturaUno h x := by
    rw [one_mul]
    exact h2.trans (mul_le_mul_of_nonneg_right hm ha)
  have hz := unir_ahorro ha (by norm_num : (0:ℝ)≤1) (pow_nonneg he k) hf
    (show (u:ℝ)≤1*alturaUno h x by simpa using h1) (by linarith [banda_alfa.1]) hb cu.parejas
  rw [one_mul,←pow_succ',show (u:ℝ)+((n-u:ℕ):ℝ)=n by exact_mod_cast Nat.add_sub_of_le hu] at hz
  rw [show (2*k+1)/2=k by omega]
  exact hz

theorem sin_vuelta (hh : 0<h) (hx : 0<x) (hd : iterar n x≠iterar (h+n) x)
    (hs : desacuerdos n x (iterar h x)=s) :
    (n:ℝ)*(1+1/(2*(h:ℝ)))^(s/2)≤7*alturaUno h x*alfaGiro^s := by
  have c : LecturaUno h n x s :=
    ⟨hh,hx,by rw [←sumar,add_comm]; exact hd,hs⟩
  have hp := altura_uno_pos hh hx
  have he : 0≤ahorroPar h := by linarith [(ahorro_banda hh).1]
  exact (mul_le_mul_of_nonneg_right (show (n:ℝ)≤n+6*alturaUno h x by linarith)
    (pow_nonneg he (s/2))).trans c.cualquier_saldo

#check sin_vuelta
#print axioms LecturaUno.cualquier_saldo
#print axioms sin_vuelta
end Camaleonas
