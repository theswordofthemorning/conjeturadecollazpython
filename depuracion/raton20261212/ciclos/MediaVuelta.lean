/- Con el piso verificado de 2^71, las dos mitades de una vuelta
   con fases opuestas distintas difieren en al menos 82 lugares. -/
import SumaMitad
namespace Camaleonas
open Salidas TresUnos Real Finset Copa
variable {l x y : ℕ}

set_option maxRecDepth 4096 in
theorem mitad_minima (h : Opuestas l x y) (hx : 2^71≤x)
    (hm : ∀ i, x≤ iterar i x) (hc : l<2^66 ∨ CotaRhin) : 82≤desacuerdos l x y := by
  by_contra! hh
  have hd : desacuerdos l x y≤81 := by omega
  have h0 : 0<x := by omega
  have hl := mitad_acotada h h0 hm hd hc
  have ho := minimo_impar h0 hm
  have hp := (vuelta_log h0 h.rot.longitud h.rot.vuelta ho).2
  have hu := cota_minimo h0 h.rot.longitud h.rot.vuelta ho hm
  push_cast at hu
  obtain ⟨ha,hb,_⟩ := bandas_mitad l (peso (2*l) x) hp
  have hx' : x<2^135 := by
    have ht : (l:ℝ)<2^66 := by exact_mod_cast hl
    have hv := mul_le_mul_of_nonneg_left (ha hl) (show (0:ℝ)≤3*x by positivity)
    have : (x:ℝ)<2^135 := by linarith
    exact_mod_cast this
  have hz (i : ℕ) := hx.trans (hm i)
  have hy : y<2^200 := by
    have hr : y<2^65*x := (razones_opuestas h hz hl hd 0 (Nat.zero_le l)).1
    omega
  have ht : l<10^19 := by
    have hw := plazo_desacuerdos (x:=x) (by omega : x<2^200) hy hd
      (by rw [h.ida,h.regreso]; exact h.rot.distinta.symm)
    exact hw.trans (by decide +kernel)
  have hmin : x<2^130 := by
    have hn : (l:ℝ)<10^19 := by exact_mod_cast ht
    have hv := mul_le_mul_of_nonneg_left (hb ht) (show (0:ℝ)≤3*x by positivity)
    have : (x:ℝ)<2^130 := by linarith
    exact_mod_cast this
  have mg : MediaCorta l x y := ⟨h,hl,hz,hmin,hd⟩
  exact not_le_of_gt (cuatro_rangos hp ht mg.excepcion) (mg.ponderar ho)

theorem mitad_opuesta (hV : Verificacion71) (h : Opuestas l x y) (hp : 0<x)
    (hm : ¬Llega x) (hc : l<2^66 ∨ CotaRhin) : 82≤desacuerdos l x y := by
  obtain ⟨i,hi,hl⟩ := indice_minimo h.rot.longitud h.rot.vuelta
  obtain ⟨ha,hb⟩ := h.girar i hi.le
  have hx : 2^71≤ iterar i x := by
    apply Nat.le_of_not_gt
    intro ht
    exact hm ((Copa.avanza x i).mp (hV _ (PasoGiro.iterado_positivo hp i) ht))
  rw [←hb]
  exact mitad_minima ha hx hl hc

theorem media_vuelta (hV : Verificacion71) (hp : 0<x) (hl : 0<l)
    (hv : iterar (2*l) x=x) (hd : iterar l x≠x) (hm : ¬Llega x) (hc : l<2^66 ∨ CotaRhin) :
    (82 ≤ ∑ i ∈ range l, if iterar i x%2=iterar (l+i) x%2 then (0:ℕ) else 1) ∧
    164 ≤ desacuerdos (2*l) x (iterar l x) := by
  have h : Opuestas l x (iterar l x) := ⟨⟨by omega,hv,⟨l,rfl⟩,hd.symm⟩,rfl⟩
  have ht := mitad_opuesta hV h hp hm hc
  constructor
  · rw [cantidad_desacuerdos] at ht
    simp only [sumar l]
    exact ht
  rw [h.doble]
  omega

#check media_vuelta
#print axioms mitad_minima
#print axioms mitad_opuesta
#print axioms media_vuelta
end Camaleonas
