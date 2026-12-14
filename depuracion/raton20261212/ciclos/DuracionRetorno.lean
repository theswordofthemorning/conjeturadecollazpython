/- Restar una sola vez el coste de la cola final. Antes de llegar a
   ella el peso de cada ventana no supera el saldo de diferencias más el margen (h-48)₊. -/
import PrecioRetorno
namespace Camaleonas
open Salidas TresUnos Real

noncomputable def tiempoNeto (h n x : ℕ) : ℝ :=
  n-maximoCola*alturaMovil h (iterar n x)

variable {P h x n k : ℕ}

theorem cortar_neto {u : ℕ} (hu : u≤n) :
    tiempoNeto h n x=u+tiempoNeto h (n-u) (iterar u x) := by
  unfold tiempoNeto
  rw [←sumar,Nat.add_sub_of_le hu,Nat.cast_sub hu]
  ring

theorem neto_menor (hp : PisoVentana x) (hh : 0<h) (n : ℕ) :
    tiempoNeto h n x ≤ n :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (altura_positiva hh (hp.avanzar n).positivo))

theorem ColaPeso.neto_cola {r : ℕ} (c : ColaPeso P h x n r) (hs : r+(h-48)<peso h x) :
    tiempoNeto h n x≤0 := sub_nonpos.mpr (c.positiva hs)

set_option maxHeartbeats 650000 in
theorem neto_parejas (k : ℕ) (c : ColaPeso P h x n (2*k)) :
    1000*tiempoNeto h n x≤(precioRetorno P h k:ℝ)*alturaMovil h x := by
  induction k generalizing n x with
  | zero =>
    have hz : desacuerdos n x (iterar h x)=0 := by have := c.quedan; omega
    rw [precioRetorno]
    push_cast
    linarith [c.sin_corte hz,neto_menor c.piso c.ancho n]
  | succ k ih =>
    have hp := altura_positiva c.ancho c.piso.positivo
    by_cases hw : 2*k.succ+(h-48)<peso h x
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.neto_cola hw))
        (mul_nonneg (Nat.cast_nonneg _) hp)
    have hf := Nat.le_of_not_gt hw
    have hv := c.coste_retorno hf (t:=0) (by simp)
    rw [mul_zero,add_zero] at hv
    have hm := mul_le_mul_of_nonneg_right hv hp
    by_cases hd : desacuerdos n x (iterar h x)=0
    · have h0 := mul_nonneg (factor_no_neg h (peso h x)) hp
      linarith only [hm,h0,c.sin_corte hd,neto_menor c.piso c.ancho n]
    obtain ⟨u,hu,h1,h2,h3,cu⟩ := c.corte (Nat.pos_of_ne_zero hd)
    rw [cortar_neto hu]
    by_cases hw' : 2*k.succ-1+(h-48)<peso h (iterar u x)
    · have h0 := mul_nonneg (factor_no_neg h (peso h x)) hp
      linarith only [hm,h0,h1,cu.neto_cola hw']
    by_cases hd' : desacuerdos (n-u) (iterar u x) (iterar h (iterar u x))=0
    · linarith only [hm,h1,h2,cu.sin_corte hd',neto_menor cu.piso cu.ancho (n-u)]
    obtain ⟨v,hv',h4,h5,_,cv⟩ := cu.corte (Nat.pos_of_ne_zero hd')
    have hz := c.coste_retorno hf (c.par_antes cu hf (Nat.le_of_not_gt hw') h3)
    rw [show 2*k.succ-1-1=2*k by omega] at cv
    have hc := ih cv
    rw [cortar_neto hv',←add_assoc]
    exact unir_pareja hp (Nat.cast_nonneg _) (factor_no_neg _ _) h1 h2 h4 h5 hc hz

theorem duracion_con_retorno (P : ℕ) (hr : Rotacion n x (iterar h x))
    (hh : 0<h) (ht : h≤5264) (hp : PisoVentana x) (hm : iterar h x≤x)
    (hs : desacuerdos n x (iterar h x)≤2*P) {b : ℕ} (hb : iterar h x<2^b) :
    1000*n≤(b+2*h+1)*(precioRetorno P h P+1000*maximoCola) := by
  have hw := peso_inicial hp hm
  have c : ColaPeso P h x n (2*P) :=
    ⟨hh,by omega,hp,by rw [hr.vuelta]; exact hr.distinta,by rw [hr.vuelta]; exact hw,
      by simpa using hw,le_rfl,hs⟩
  have he := neto_parejas P c
  rw [tiempoNeto,hr.vuelta] at he
  have hi := mul_le_mul_of_nonneg_right (altura_desde_minimo hh hp.positivo hb)
    (show (0:ℝ)≤precioRetorno P h P+1000*maximoCola by positivity)
  have ht' : 1000*(n:ℝ) ≤ (b+2*(h:ℝ)+1)*(precioRetorno P h P+1000*maximoCola) := by
    linarith only [he,hi]
  exact_mod_cast ht'

#print axioms neto_parejas
#print axioms duracion_con_retorno
end Camaleonas
