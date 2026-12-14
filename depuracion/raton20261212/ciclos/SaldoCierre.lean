/- Si el peso actual más el de llegada supera r, el peso no puede
   visitar cero. La cota de altura se propaga desde el final. -/
import PendienteCierre
namespace Camaleonas
open Salidas TresUnos Real

variable {P h x n r k : ℕ}

set_option maxHeartbeats 700000 in
theorem cola_cierre (c : ColaPeso P h x n r) (ht : h≤26)
    (hs : r<peso h x+peso h (iterar n x)) (hk : k+peso h (iterar n x)=r+16) :
    alturaMovil h x≤costeCierre (k+1)*alturaMovil h (iterar n x) ∧
    (n:ℝ)≤(r+1:ℝ)*(costeCierre (k+1)*alturaMovil h (iterar n x)) := by
  induction r using Nat.strong_induction_on generalizing n x k with
  | h r ih =>
    have hf := altura_positiva c.ancho (c.piso.avanzar n).positivo
    have hq : pisoCierre k≤peso h x := by
      have hw := peso_trasladado h n x
      have hv := c.quedan
      unfold desacuerdos at hv
      unfold pisoCierre
      omega
    have ft := tramo_cierre c.ancho ht c.piso c.separadas hq (piso_cierre k).2 (n:=n)
    by_cases hz : desacuerdos n x (iterar h x)=0
    · have ha := ft hz n (by omega)
      have hc : 1≤costeCierre k := cierre_mono (Nat.zero_le k)
      have hb := aplicar_cierre hf ha
        (le_mul_of_one_le_left hf (show (1:ℝ)≤costeCierre k by exact_mod_cast hc))
      refine ⟨hb,?_⟩
      have hw := le_mul_of_one_le_left ((altura_positiva c.ancho c.piso.positivo).trans hb)
        (show (1:ℝ)≤r+1 by simp)
      linarith [c.sin_corte hz]
    obtain ⟨i,hi,hz',he⟩ := elegir_primero (Nat.pos_of_ne_zero hz)
    have hr := c.quedan
    have h0 : 0<r := by omega
    have h1 := c.primero
    have h2 := c.saldo
    have h3 := c.ultimo
    have hk' : 0<k := by omega
    have hw := peso_trasladado h (i+1) x
    have hd := desacuerdos_suma (i+1) (n-(i+1)) x (iterar h x)
    rw [Nat.add_sub_of_le hi,he,←sumar,add_comm h (i+1),sumar (i+1) h] at hd
    have hy : iterar (n-(i+1)) (iterar (i+1) x)=iterar n x := by rw [←sumar,Nat.add_sub_of_le hi]
    unfold desacuerdos at he
    have cu : ColaPeso P h (iterar (i+1) x) (n-(i+1)) (r-1) :=
      ⟨c.ancho,c.tope,c.piso.avanzar _,by rw [hy]; exact c.distinta,
       by rw [hy]; exact h3,by omega,by omega,by omega⟩
    have ha := ih (r-1) (by omega) (k:=k-1) cu (by rw [hy]; omega) (by rw [hy]; omega)
    rw [hy,Nat.sub_add_cancel hk'] at ha
    have hb := aplicar_cierre hf
      (tramo_cierre c.ancho ht c.piso c.separadas hq (piso_cierre k).2 hz' (i+1) le_rfl) ha.1
    refine ⟨hb,?_⟩
    have hl := plazo_movil c.ancho c.piso.positivo c.separadas hz'
    have ht' : (n:ℝ)=i+1+((n-(i+1):ℕ):ℝ) := by exact_mod_cast (Nat.add_sub_of_le hi).symm
    have hv : ((r-1:ℕ):ℝ)+1=r := by exact_mod_cast Nat.sub_add_cancel h0
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show (costeCierre k:ℝ)≤costeCierre (k+1) by exact_mod_cast cierre_mono (Nat.le_succ k)) hf)
      (Nat.cast_nonneg (α:=ℝ) r)
    rw [hv] at ha
    linarith only [hl,ht',hu,hb,ha.2]

def maximoCierre : ℕ := 780178153757352

noncomputable def netoCierre (h n x : ℕ) : ℝ :=
  n-maximoCierre*alturaMovil h (iterar n x)

theorem ColaPeso.final_positivo (c : ColaPeso P h x n r) (ht : h≤26)
    (hs : r<peso h x+peso h (iterar n x)) : netoCierre h n x≤0 := by
  have hu := c.ultimo
  have hv := PasoGiro.longitud_peso h x
  let k := r+16-peso h (iterar n x)
  have hk : k+peso h (iterar n x)=r+16 := by unfold k; omega
  have hp := (cola_cierre c ht hs hk).2
  rw [←mul_assoc] at hp
  have hw : (r+1)*costeCierre (k+1) ≤ maximoCierre :=
    (Nat.mul_le_mul (show r+1≤42 by omega) (cierre_mono (show k+1≤42 by omega))).trans (by decide +kernel)
  exact sub_nonpos.mpr (hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (altura_positiva c.ancho (c.piso.avanzar n).positivo)))

#print axioms cola_cierre
#print axioms ColaPeso.final_positivo
end Camaleonas
