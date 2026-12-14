/- r es la cantidad máxima de desacuerdos que aún queda por consumir.
   El primer peso está acotado tanto desde la salida como desde el cierre. -/
import PresupuestoPeso
namespace Camaleonas
open Salidas TresUnos

structure ColaPeso (P h x n r : ℕ) : Prop where
  ancho : 0<h
  tope : h≤5264
  piso : PisoVentana x
  distinta : iterar n x≠iterar h (iterar n x)
  ultimo : peso h (iterar n x)≤631*h/1000
  primero : peso h x≤631*h/1000+(2*P-r)
  saldo : r≤2*P
  quedan : desacuerdos n x (iterar h x)≤r

variable {P h x n r : ℕ}

theorem ColaPeso.separadas (c : ColaPeso P h x n r) : x≠iterar h x := by
  intro he
  apply c.distinta
  rw [←sumar,add_comm,sumar,←he]

theorem ColaPeso.techo (c : ColaPeso P h x n r) :
    peso h x≤631*h/1000+radioPeso P (2*P-r) := by
  have hd := c.quedan
  unfold desacuerdos at hd
  have := peso_trasladado h n x
  have ha := c.primero
  have hb := c.ultimo
  unfold radioPeso
  omega

theorem ColaPeso.corte (c : ColaPeso P h x n r) (hd : 0<desacuerdos n x (iterar h x)) :
    ∃ u, u≤n ∧ (u:ℝ)≤alturaMovil h x ∧
      alturaMovil h (iterar u x) ≤ factorVentana h (peso h x)*alturaMovil h x ∧
      peso h x≠peso h (iterar u x) ∧ ColaPeso P h (iterar u x) (n-u) (r-1) := by
  obtain ⟨i,hi,hz,he⟩ := elegir_primero hd
  obtain ⟨hu,hv⟩ := cierra_tramo c.ancho c.tope c.piso c.separadas hz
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

theorem ColaPeso.sin_corte (c : ColaPeso P h x n r) (hd : desacuerdos n x (iterar h x)=0) :
    (n:ℝ)≤alturaMovil h x := by
  linarith [plazo_movil c.ancho c.piso.positivo c.separadas hd]

set_option maxHeartbeats 650000 in
theorem duracion_parejas (k : ℕ) (c : ColaPeso P h x n (2*k)) :
    1000*(n:ℝ)≤(precioParejas P (min h 128) k:ℝ)*alturaMovil h x := by
  induction k generalizing n x with
  | zero =>
    have hz : desacuerdos n x (iterar h x)=0 := by have := c.quedan; omega
    rw [precioParejas]
    push_cast
    linarith [c.sin_corte hz]
  | succ k ih =>
    have hp := altura_positiva c.ancho c.piso.positivo
    have hv := precio_uno (k:=k) c.ancho (PasoGiro.longitud_peso h x) c.techo
    have hw := mul_le_mul_of_nonneg_right hv hp
    by_cases hd : desacuerdos n x (iterar h x)=0
    · have h0 := mul_nonneg (factor_no_neg h (peso h x)) hp
      linarith only [hw,h0,c.sin_corte hd]
    obtain ⟨u,hu,h1,h2,h3,cu⟩ := c.corte (Nat.pos_of_ne_zero hd)
    have he : (n:ℝ)=u+((n-u:ℕ):ℝ) := by exact_mod_cast (Nat.add_sub_of_le hu).symm
    by_cases hd' : desacuerdos (n-u) (iterar u x) (iterar h (iterar u x))=0
    · linarith only [hw,h1,h2,he,cu.sin_corte hd']
    obtain ⟨v,hv',h4,h5,_,cv⟩ := cu.corte (Nat.pos_of_ne_zero hd')
    have ha := c.saldo
    have hb := cu.techo
    rw [show 2*P-(2*k.succ-1)=2*P-2*(k+1)+1 by omega] at hb
    have ht := precio_cubre (k:=k) c.ancho (PasoGiro.longitud_peso h x)
      (PasoGiro.longitud_peso h (iterar u x)) h3 c.techo hb
    rw [show 2*k.succ-1-1=2*k by omega] at cv
    have hc := ih cv
    rw [show (n:ℝ)=u+v+((n-u-v:ℕ):ℝ) by exact_mod_cast (show n=u+v+(n-u-v) by omega)]
    exact unir_pareja hp (Nat.cast_nonneg _) (factor_no_neg _ _) h1 h2 h4 h5 hc ht

theorem duracion_corta (P : ℕ) (hr : Rotacion n x (iterar h x)) (hh : 0<h) (ht : h≤5264)
    (hp : PisoVentana x) (hm : iterar h x≤x) (hs : desacuerdos n x (iterar h x)≤2*P)
    {b : ℕ} (hb : iterar h x<2^b) :
    1000*n≤(b+2*h+1)*precioParejas P (min h 128) P := by
  have hw := peso_inicial hp hm
  have c : ColaPeso P h x n (2*P) :=
    ⟨hh,ht,hp,by rw [hr.vuelta]; exact hr.distinta,by rw [hr.vuelta]; exact hw,by simpa using hw,le_rfl,hs⟩
  have he := (duracion_parejas P c).trans
    (mul_le_mul_of_nonneg_left (altura_desde_minimo hh hp.positivo hb) (Nat.cast_nonneg _))
  rw [mul_comm (precioParejas _ _ _:ℝ)] at he
  exact_mod_cast he

#print axioms ColaPeso.corte
#print axioms duracion_parejas
#print axioms duracion_corta
end Camaleonas
