/- La altura final paga todos los tramos a partir del primer peso
   que ya no podrá bajar a cero. -/
import RetornoPeso
namespace Camaleonas
open Salidas TresUnos Real

variable {P h x n r : ℕ}

theorem retroceso_entre {a b : ℕ} (he : a≤b) : cotaRetroceso a≤cotaRetroceso b :=
  monotone_nat_of_le_succ retroceso_mono he

theorem retroceso_real (r : ℕ) : (1:ℝ)≤cotaRetroceso r := by
  have he : 1≤cotaRetroceso r := retroceso_entre (Nat.zero_le r)
  exact_mod_cast he

set_option maxHeartbeats 600000 in
theorem cola_sin_cero (hh : 0<h) (hp : PisoVentana x)
    (hn : iterar n x≠iterar h (iterar n x)) (hs : r+(h-48)<peso h x)
    (hc : desacuerdos n x (iterar h x)≤r) :
    alturaMovil h x≤cotaRetroceso (r+1)*alturaMovil h (iterar n x) ∧
    (n:ℝ)≤(r+1:ℝ)*(cotaRetroceso (r+1)*alturaMovil h (iterar n x)) := by
  induction r using Nat.strong_induction_on generalizing n x with
  | h r ih =>
    have hd : x≠iterar h x := by
      intro he
      apply hn
      rw [←sumar,add_comm,sumar,←he]
    have hf := altura_positiva hh (hp.avanzar n).positivo
    by_cases hz : desacuerdos n x (iterar h x)=0
    · have ha := descenso_tramo hh hp hd hs hz n (by omega)
      have hb := aplicar_retroceso hf ha (le_mul_of_one_le_left hf (retroceso_real r))
      refine ⟨hb,?_⟩
      have hu := plazo_movil hh hp.positivo hd hz
      have hw := le_mul_of_one_le_left ((altura_positiva hh hp.positivo).trans hb)
        (show (1:ℝ)≤r+1 by simp)
      linarith
    obtain ⟨i,hi,hz',he⟩ := elegir_primero (Nat.pos_of_ne_zero hz)
    have h0 : 0<r := by omega
    have he' := desacuerdos_suma (i+1) (n-(i+1)) x (iterar h x)
    rw [Nat.add_sub_of_le hi,he,←sumar,add_comm h (i+1),sumar (i+1) h] at he'
    have hq : r-1+(h-48)<peso h (iterar (i+1) x) := by
      have := peso_trasladado h (i+1) x
      unfold desacuerdos at he
      omega
    have ha := ih (r-1) (by omega) (n:=n-(i+1)) (hp.avanzar (i+1))
      (by rw [←sumar,Nat.add_sub_of_le hi]; exact hn) hq (by omega)
    rw [←sumar (i+1) (n-(i+1)),Nat.add_sub_of_le hi,Nat.sub_add_cancel h0] at ha
    have hb := aplicar_retroceso hf (descenso_tramo hh hp hd hs hz' (i+1) le_rfl) ha.1
    refine ⟨hb,?_⟩
    have h1 := plazo_movil hh hp.positivo hd hz'
    have h2 : (n:ℝ)=i+1+((n-(i+1):ℕ):ℝ) := by exact_mod_cast (Nat.add_sub_of_le hi).symm
    have h3 : ((r-1:ℕ):ℝ)+1=r := by exact_mod_cast Nat.sub_add_cancel h0
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show (cotaRetroceso r:ℝ)≤cotaRetroceso (r+1) by exact_mod_cast retroceso_mono r) hf)
      (Nat.cast_nonneg (α:=ℝ) r)
    rw [h3] at ha
    linarith only [h1,h2,h4,hb,ha.2]

def maximoCola : ℕ := 266638575961584

theorem ColaPeso.positiva (c : ColaPeso P h x n r) (hs : r+(h-48)<peso h x) :
    (n:ℝ)≤maximoCola*alturaMovil h (iterar n x) := by
  have hp := (cola_sin_cero c.ancho c.piso c.distinta hs c.quedan).2
  rw [←mul_assoc] at hp
  have hr : r+1≤48 := by have := PasoGiro.longitud_peso h x; omega
  have hw : (r+1)*cotaRetroceso (r+1) ≤ maximoCola :=
    (Nat.mul_le_mul hr (retroceso_entre hr)).trans (by decide +kernel)
  exact hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw)
    (altura_positiva c.ancho (c.piso.avanzar n).positivo))

#print axioms cola_sin_cero
#print axioms ColaPeso.positiva
end Camaleonas
