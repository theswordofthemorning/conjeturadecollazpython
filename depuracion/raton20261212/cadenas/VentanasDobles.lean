/- Aplicación a ventanas disjuntas de un giro propio. La anchura inicial
   se mide en el mínimo y se transporta por los a saltos. -/
import PlazoDoble
import OrdenExacto
namespace Camaleonas.Doble
open Salidas CadenaDeCortes Real
variable {a n x h s L K : ℕ}

theorem ventanas (he : Estimacion 3 60000 K) (hR : CotaRhin)
    (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s)
    (ha : 0<a) (hl : Separados n h a L) :
    (L:ℝ)≤2*margen ((15+a)*s) K*(7/5:ℝ)^(s/a) := by
  have hr := hc.rotacion hh hu
  have hb := log_por_distancia hR hc hh hu hs hp
  obtain ⟨i,_,hm⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨hg,hd⟩ := girar_sin_tope hr i
  have hmin := minimo_por_rhin hR hc.largo (PasoGiro.iterado_positivo hc.positivo i) hg.vuelta hm
  have hn := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hb)
  have ht := Nat.pow_lt_pow_left hn (by decide : 15≠0)
  rw [←pow_mul,mul_comm s] at ht
  have hv : iterar h (iterar i x)=iterar i (iterar h x) := by rw [←sumar,add_comm,sumar]
  have hs' := hd.le.trans hs
  have hf := (Nat.pow_le_pow_right (by decide : 0<3) (Nat.div_le_div_right hs')).trans
    (crece_ancho (s/2))
  have hf' := hf.trans (Nat.pow_le_pow_right (by decide)
    (by unfold siguienteAncho; omega : siguienteAncho (s/2)≤s))
  have limite (j : ℕ) (hj : j≤a) : iterar (j*h) (iterar i x)<2^((15+a)*s) := by
    have h0 := (cadena_bits hg hv hf' 0 j (15*s)).1
    simp only [zero_mul,iterar,zero_add] at h0
    rw [add_mul]
    exact (h0 (hmin.trans_lt ht)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))
  obtain ⟨j,hj,hj'⟩ := cuenta_separada hg hl ha
  have h1 := limite j hj.le
  have h2 := limite (j+1) hj
  rw [Nat.succ_mul,add_comm _ h,sumar,hv] at h2
  exact duracion he h1 h2 (hj'.trans (Nat.div_le_div_right hs'))
    (girar_sin_tope (girar_sin_tope hg (j*h)).1 L).1.distinta

theorem media (he : Estimacion 3 60000 K) (hR : CotaRhin)
    (hc : CicloPropio (2*h) x) (hh : 0<h)
    (hs : desacuerdos (2*h) x (iterar h x)≤s) (hp : 82≤s) :
    (h:ℝ)≤2*margen (17*s) K*(7/5:ℝ)^(s/2) := by
  have hl : Separados (2*h) h 2 h := by
    refine ⟨by omega,?_⟩
    intro t ht ht'
    rw [show t=1 by omega,one_mul,Nat.mod_eq_of_lt (by omega : h<2*h)]
    omega
  have hz := ventanas he hR hc hh (by omega) hs hp (by decide) hl
  rw [show (15:ℕ)+2=17 by decide] at hz
  exact hz

#check media
#print axioms ventanas
#print axioms media
end Camaleonas.Doble
