/- Duración con el peso final conocido. El caso k=0 aún permite
   un tramo de peso cero antes de entrar en la cola. -/
import PrecioCierre
namespace Camaleonas
open Salidas TresUnos Real

variable {P h x n k r : ℕ}

set_option maxHeartbeats 650000 in
theorem presupuesto_cierre (k : ℕ) (c : ColaPeso P h x n r) (ht : h≤26)
    (hr : r=k+peso h (iterar n x)) (hs : peso h x+k≤2*P) (ha : peso h x%2=k%2) :
    1000*netoCierre h n x≤(precioCierre P h k:ℝ)*alturaMovil h x := by
  induction k using Nat.strong_induction_on generalizing x n r with
  | h k ih =>
    have hp := altura_positiva c.ancho c.piso.positivo
    by_cases hw : r<peso h x+peso h (iterar n x)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.final_positivo ht hw))
        (mul_nonneg (Nat.cast_nonneg _) hp)
    by_cases hd : desacuerdos n x (iterar h x)=0
    · have hf := mul_nonneg (Nat.cast_nonneg (α:=ℝ) maximoCierre) (altura_positiva c.ancho (c.piso.avanzar n).positivo)
      have hm := precio_cierre_mono P c.ancho (Nat.zero_le k)
      rw [precioCierre] at hm
      have hl := mul_le_mul_of_nonneg_right (show (1000:ℝ)≤precioCierre P h k by exact_mod_cast hm) hp
      unfold netoCierre
      linarith only [c.sin_corte hd,hf,hl]
    obtain ⟨u,hu,h1,h2,h3,cu⟩ := c.paso_cierre hd
    have hy : iterar (n-u) (iterar u x)=iterar n x := by rw [←sumar,Nat.add_sub_of_le hu]
    rw [cortar_cierre hu]
    cases k with
    | zero =>
      have hf := cu.final_positivo ht (by rw [hy]; omega)
      rw [precioCierre]
      push_cast
      linarith only [h1,hf]
    | succ k =>
      have hv := ih k (by omega) cu (by rw [hy]; omega) (by omega) (by omega)
      have hq : peso h x≤topeCierre P h (k+1) := by
        have := PasoGiro.longitud_peso h x
        unfold topeCierre
        omega
      have hl := mul_le_mul_of_nonneg_right (precio_cierre_real c.ancho hq) hp
      have hf := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (precioCierre P h k))
      linarith only [h1,hv,hl,hf]

def totalCierre (P h : ℕ) := precioCierre P h (2*P)+1000*maximoCierre

theorem duracion_cierre (P : ℕ) (hP : 8≤P) (hr : Rotacion n x (iterar h x))
    (hh : 0<h) (ht : h≤26) (hp : PisoVentana x) (hm : iterar h x≤x)
    (hs : desacuerdos n x (iterar h x)≤2*P) {b : ℕ} (hb : iterar h x<2^b) :
    1000*n≤(b+2*h+1)*totalCierre P h := by
  have hw := peso_inicial hp hm
  have c : ColaPeso P h x n (2*P) :=
    ⟨hh,by omega,hp,by rw [hr.vuelta]; exact hr.distinta,by rw [hr.vuelta]; exact hw,
      by simpa using hw,le_rfl,hs⟩
  let k := 2*P-peso h x
  have he := presupuesto_cierre k c ht (by rw [hr.vuelta]; unfold k; omega)
    (by unfold k; omega) (by unfold k; omega)
  rw [netoCierre,hr.vuelta] at he
  have h0 := altura_positiva hh hp.positivo
  have hl := mul_le_mul_of_nonneg_right
    (show (precioCierre P h k:ℝ)≤precioCierre P h (2*P) by
      exact_mod_cast precio_cierre_mono P hh (Nat.sub_le _ _)) h0
  have hi := mul_le_mul_of_nonneg_right (altura_desde_minimo hh hp.positivo hb)
    (show (0:ℝ)≤precioCierre P h (2*P)+1000*maximoCierre by positivity)
  have ht' : 1000*(n:ℝ) ≤ (b+2*(h:ℝ)+1)*(precioCierre P h (2*P)+1000*maximoCierre) := by
    linarith only [he,hl,hi]
  unfold totalCierre
  exact_mod_cast ht'

#print axioms presupuesto_cierre
#print axioms duracion_cierre
end Camaleonas
