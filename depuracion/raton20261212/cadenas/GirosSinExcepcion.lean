/- Uniformidad respecto al orden del giro. Separa las dos premisas
   externas de las deducciones puramente aritméticas. -/
import PendienteLibre
import DesplazamientoUno
namespace Camaleonas.Subespacios
open Salidas PasoGiro
variable {a n x h s R C : ℕ}

theorem grupo_giro (he : Prefijo R C) (hp : 0<R) (hR : CotaRhin)
    (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤s) (hl : 82≤s) :
    n≤17^(s/R+1)*(16*s+C) := by
  have hr := hc.rotacion hh hu
  have hb := log_por_distancia hR hc hh hu hs hl
  obtain ⟨i,_,hm⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨hg,hd⟩ := girar_sin_tope hr i
  have hx := iterado_positivo hc.positivo i
  have hy := iterado_positivo (iterado_positivo hc.positivo h) i
  have hmin := minimo_por_rhin hR hc.largo hx hg.vuelta hm
  have hn := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hb)
  have ht := Nat.pow_lt_pow_left hn (by decide : 15≠0)
  rw [←pow_mul,mul_comm s] at ht
  have hs' := hd.le.trans hs
  have hf := (Nat.pow_le_pow_right (by decide : 0<3) (Nat.div_le_div_right hs')).trans
    (crece_ancho (s/2))
  have hf' := hf.trans (Nat.pow_le_pow_right (by decide)
    (by unfold siguienteAncho; omega : siguienteAncho (s/2)≤s))
  have h1 := hmin.trans_lt ht
  have h2 := razon_bits hg hf' h1
  rw [show 15*s+s=16*s by omega] at h2
  have hw := h1.trans_le (Nat.pow_le_pow_right (by decide) (show 15*s≤16*s by omega))
  exact (Nat.le_add_right n _).trans (cota_grupos he hp hx hy hw h2
    (by rw [hg.vuelta,vuelta_rotada hg]; exact hg.distinta) hs')

theorem todos_los_giros (hf : CotasFijas) (hR : CotaRhin) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n x h : ℕ}, CicloPropio n x → 0<h → h<n →
      a*n.log2 ≤ desacuerdos n x (iterar h x)+E := by
  obtain ⟨C,he⟩ := hf (6*a)
  refine ⟨82+a*((17*(96*a+C)).log2+1),?_⟩
  intro n x h hc hh hu
  let s := desacuerdos n x (iterar h x)+82
  have hn := grupo_giro he (by omega) hR hc hh hu (show desacuerdos n x (iterar h x)≤s by
    unfold s; omega) (by unfold s; omega)
  have hb : 16*s+C≤(96*a+C)*(s/(6*a)+1) := by
    have hl : s≤6*a*(s/(6*a)+1) := by
      rw [Nat.mul_succ]
      have := Nat.div_add_mod s (6*a)
      have := Nat.mod_lt s (by omega : 0<6*a)
      omega
    have hd := Nat.mul_le_mul_left 16 hl
    rw [←mul_assoc,←mul_assoc,show 16*6=96 by decide] at hd
    rw [add_mul]
    exact Nat.add_le_add hd (Nat.le_mul_of_pos_right C (Nat.succ_pos _))
  have := absorber ha hn hb
  unfold s at this
  omega

#check todos_los_giros
#print axioms grupo_giro
#print axioms todos_los_giros
end Camaleonas.Subespacios
