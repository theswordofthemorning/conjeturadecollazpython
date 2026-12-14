/- Al cambiar el origen de la palabra circular una ventana puede
   separarse en dos. Se conservan ambas imágenes para todos los inicios. -/
import EscalasIntervalos
import DesplazamientoUno
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset PasoGiro
variable {x y n h L i s : ℕ} {I : Finset ℕ}

theorem girar (hr : Rotacion n x y) (hi : i<n) (hc : Cubre (Distinta x y) n L I) :
    ∃ J : Finset ℕ, J.card≤2*I.card ∧
      Cubre (Distinta (iterar i x) (iterar i y)) n L J := by
  let A := I.image (·-i)
  let D := I.image (fun u => u+n-i)
  refine ⟨A∪D,?_,?_⟩
  · rw [two_mul]
    exact (card_union_le A D).trans (Nat.add_le_add card_image_le card_image_le)
  intro t ht hd
  unfold Distinta at hd
  rw [←sumar,←sumar] at hd
  by_cases hu : i+t<n
  · obtain ⟨u,hv,h1,h2⟩ := hc (i+t) hu hd
    exact ⟨u-i,mem_union.mpr (.inl (mem_image_of_mem (fun v => v-i) hv)),by omega,by omega⟩
  rw [←Nat.add_sub_of_le (show n ≤ i+t by omega),sumar,sumar,hr.vuelta,vuelta_rotada hr] at hd
  obtain ⟨u,hv,h1,h2⟩ := hc (i+t-n) (by omega) hd
  exact ⟨u+n-i,mem_union.mpr (.inr (mem_image_of_mem (fun v => v+n-i) hv)),by omega,by omega⟩

theorem altura_giro (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : desacuerdos n x (iterar h x)≤s) (hl : 82≤s) :
    ∃ i<n, iterar i x<2^(16*s) ∧ iterar i (iterar h x)<2^(16*s) := by
  have hr := hc.rotacion hh hu
  have hb := log_por_distancia hR hc hh hu hs hl
  obtain ⟨i,hi,hm⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨hg,hd⟩ := girar_sin_tope hr i
  have hmin := minimo_por_rhin hR hc.largo (iterado_positivo hc.positivo i) hg.vuelta hm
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
  exact ⟨i,hi,h1.trans_le (Nat.pow_le_pow_right (by decide) (show 15*s≤16*s by omega)),h2⟩

#print axioms girar
#print axioms altura_giro
end Camaleonas.Intervalos
