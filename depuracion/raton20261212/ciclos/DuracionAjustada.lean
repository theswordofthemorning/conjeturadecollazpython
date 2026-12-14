/- Con d≤12 y el saldo exacto se puede limitar la cola usando menos
   de los factores de la misma sucesión G. -/
import PrecioAjustado
import MinimoAjustado
namespace Camaleonas
open Salidas TresUnos Real

variable {P h x n k r : ℕ}

def colaAjustada (h : ℕ) := (h+631*h/1000)*costeCierre (h+16)

noncomputable def netoAjustado (h n x : ℕ) : ℝ :=
  n-colaAjustada h*alturaMovil h (iterar n x)

theorem ColaPeso.final_ajustado (c : ColaPeso P h x n r) (ht : h≤26)
    (hs : r<peso h x+peso h (iterar n x)) : netoAjustado h n x≤0 := by
  have hu := c.ultimo
  have hv := PasoGiro.longitud_peso h x
  let k := r+16-peso h (iterar n x)
  have hk : k+peso h (iterar n x)=r+16 := by unfold k; omega
  have hp := (cola_cierre c ht hs hk).2
  rw [←mul_assoc] at hp
  have hw : (r+1)*costeCierre (k+1) ≤ colaAjustada h :=
    Nat.mul_le_mul (show r+1≤h+631*h/1000 by omega) (cierre_mono (show k+1≤h+16 by omega))
  exact sub_nonpos.mpr (hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (altura_positiva c.ancho (c.piso.avanzar n).positivo)))

theorem ColaPeso.paso_ajustado (c : ColaPeso P h x n r) (hd : desacuerdos n x (iterar h x)≠0) :
    ∃ u, u≤n ∧ (u:ℝ)≤alturaMovil h x ∧
      alturaMovil h (iterar u x) ≤ alturaMovil h x+(u:ℝ)*(razonAjustada h (max 1 (peso h x))-1) ∧
      (peso h x+1=peso h (iterar u x) ∨ peso h (iterar u x)+1=peso h x) ∧
      ColaPeso P h (iterar u x) (n-u) (r-1) := by
  obtain ⟨i,hi,hz,he⟩ := elegir_primero (Nat.pos_of_ne_zero hd)
  obtain ⟨hu,_⟩ := cierra_tramo c.ancho c.tope c.piso c.separadas hz
  have hv := tramo_ajustado c.ancho c.tope c.piso hz
  rw [←Nat.cast_add_one] at hv
  have hs := c.quedan
  have h1 := c.primero
  have h2 := c.saldo
  have hw := peso_trasladado h (i+1) x
  have ht := desacuerdos_suma (i+1) (n-(i+1)) x (iterar h x)
  rw [Nat.add_sub_of_le hi,he,←sumar,add_comm h (i+1),sumar (i+1) h] at ht
  unfold desacuerdos at he
  refine ⟨i+1,hi,hu,hv,by omega,c.ancho,c.tope,c.piso.avanzar _,?_,?_,by omega,by omega,by omega⟩
  · rw [←sumar,Nat.add_sub_of_le hi]
    exact c.distinta
  rw [←sumar,Nat.add_sub_of_le hi]
  exact c.ultimo

theorem cortar_ajustado {u : ℕ} (hu : u≤n) :
    netoAjustado h n x=u+netoAjustado h (n-u) (iterar u x) := by
  unfold netoAjustado
  rw [←sumar,Nat.add_sub_of_le hu,Nat.cast_sub hu]
  ring

set_option maxHeartbeats 650000 in
theorem presupuesto_ajustado (k : ℕ) (c : ColaPeso P h x n r) (ht : h≤26)
    (hr : r=k+peso h (iterar n x)) (hs : peso h x+k≤2*P) (ha : peso h x%2=k%2) :
    1000*netoAjustado h n x≤(precioAjustado P h k:ℝ)*alturaMovil h x := by
  induction k using Nat.strong_induction_on generalizing x n r with
  | h k ih =>
    have hp := altura_positiva c.ancho c.piso.positivo
    by_cases hw : r<peso h x+peso h (iterar n x)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.final_ajustado ht hw))
        (mul_nonneg (Nat.cast_nonneg _) hp)
    by_cases hd : desacuerdos n x (iterar h x)=0
    · have hf := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (colaAjustada h)) (altura_positiva c.ancho (c.piso.avanzar n).positivo)
      have hm := ajustado_mono P h (Nat.zero_le k)
      rw [precioAjustado] at hm
      have hl := mul_le_mul_of_nonneg_right (show (1000:ℝ)≤precioAjustado P h k by exact_mod_cast hm) hp
      unfold netoAjustado
      linarith only [c.sin_corte hd,hf,hl]
    obtain ⟨u,hu,h1,h2,h3,cu⟩ := c.paso_ajustado hd
    have hy : iterar (n-u) (iterar u x)=iterar n x := by rw [←sumar,Nat.add_sub_of_le hu]
    rw [cortar_ajustado hu]
    cases k with
    | zero =>
      have hf := cu.final_ajustado ht (by rw [hy]; omega)
      rw [precioAjustado]
      push_cast
      linarith only [h1,hf]
    | succ k =>
      have hv := ih k (by omega) cu (by rw [hy]; omega) (by omega) (by omega)
      have hq : peso h x≤topeCierre P h (k+1) := by
        have := PasoGiro.longitud_peso h x
        unfold topeCierre
        omega
      have hm : (precioAjustado P h k:ℝ)≤precioAjustado P h (k+1) := by
        exact_mod_cast ajustado_mono P h (Nat.le_succ k)
      exact sumar_ajuste (Nat.cast_nonneg _) hm (Nat.cast_nonneg _) h1 h2 hv (ajuste_real c.ancho hq)

def totalAjustado (P h : ℕ) := precioAjustado P h (2*P)+1000*colaAjustada h

theorem duracion_ajustada (P : ℕ) (hP : 8≤P) (hr : Rotacion n x (iterar h x))
    (hh : 0<h) (ht : h≤26) (hp : PisoVentana x) (hm : iterar h x≤x)
    (hs : desacuerdos n x (iterar h x)≤2*P) {b : ℕ} (hb : iterar h x<2^b) :
    2000*n≤(2*b+3*h+3)*totalAjustado P h := by
  have hw := peso_inicial hp hm
  have c : ColaPeso P h x n (2*P) :=
    ⟨hh,by omega,hp,by rw [hr.vuelta]; exact hr.distinta,by rw [hr.vuelta]; exact hw,
      by simpa using hw,le_rfl,hs⟩
  let k := 2*P-peso h x
  have he := presupuesto_ajustado k c ht (by rw [hr.vuelta]; unfold k; omega)
    (by unfold k; omega) (by unfold k; omega)
  rw [netoAjustado,hr.vuelta] at he
  have h0 := altura_positiva hh hp.positivo
  have hl := mul_le_mul_of_nonneg_right
    (show (precioAjustado P h k:ℝ)≤precioAjustado P h (2*P) by
      exact_mod_cast ajustado_mono P h (Nat.sub_le _ _)) h0
  have hi := mul_le_mul_of_nonneg_right (altura_ajustada hh hp.positivo hb)
    (show (0:ℝ)≤precioAjustado P h (2*P)+1000*colaAjustada h by positivity)
  have ht' : 2000*(n:ℝ) ≤ (2*b+3*(h:ℝ)+3)*(precioAjustado P h (2*P)+1000*colaAjustada h) := by
    linarith only [he,hl,hi]
  unfold totalAjustado
  exact_mod_cast ht'

#print axioms ColaPeso.final_ajustado
#print axioms presupuesto_ajustado
#print axioms duracion_ajustada
end Camaleonas
