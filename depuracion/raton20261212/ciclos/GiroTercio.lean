/- Un giro de orden tres y su inverso en un ciclo positivo entero. -/
import SumaTercios
namespace Camaleonas
open Salidas TresUnos Real Finset Copa

variable {l x y z : ℕ}

theorem tercio_minimo (h : Tercios l x y z) (hx : 2^71≤x) (hm : ∀ i, x≤ iterar i x)
    (hc : l<2^64 ∨ CotaRhin) : 238≤desacuerdos (3*l) x y := by
  by_contra! hh
  have hs : desacuerdos (3*l) x y≤236 := by have := paridad_rotacion h.rot; omega
  have h0 : 0<x := by omega
  have hl := largo_tercios h h0 hm hs hc
  have ho := minimo_impar h0 hm
  have hp := (vuelta_log h0 h.rot.longitud h.rot.vuelta ho).2
  have hu := cota_minimo h0 h.rot.longitud h.rot.vuelta ho hm
  push_cast at hu
  have hd := (bandas_tercios l (peso (3*l) x) hp).1 hl
  have hmin : x<2^130 := by
    have ht : (l:ℝ)<2^64 := by exact_mod_cast hl
    have hv := mul_le_mul_of_nonneg_left hd (show (0:ℝ)≤3*x by positivity)
    have : (x:ℝ)<2^130 := by linarith
    exact_mod_cast this
  have hg : TresCorta l x y z := ⟨h,hl,fun i => hx.trans (hm i),hs⟩
  exact not_le_of_gt (rangos_tercios hp (hg.tope hmin)) (hg.ponderar hmin ho)

theorem tercio_fase (hV : Verificacion71) (h : Tercios l x y z) (hp : 0<x)
    (hm : ¬Llega x) (hc : l<2^64 ∨ CotaRhin) : 238≤desacuerdos (3*l) x y := by
  obtain ⟨i,hi,hl⟩ := indice_minimo h.rot.longitud h.rot.vuelta
  obtain ⟨ha,hb⟩ := h.girar i hi.le
  have hx : 2^71≤ iterar i x := by
    apply Nat.le_of_not_gt
    intro ht
    exact hm ((Copa.avanza x i).mp (hV _ (PasoGiro.iterado_positivo hp i) ht))
  rw [←hb]
  exact tercio_minimo ha hx hl hc

theorem giro_tercio (hV : Verificacion71) (hp : 0<x) (hl : 0<l)
    (hv : iterar (3*l) x=x) (hd : iterar l x≠x) (hm : ¬Llega x) (hc : l<2^64 ∨ CotaRhin) :
    (238 ≤ ∑ i ∈ range (3*l), if iterar i x%2=iterar (l+i) x%2 then (0:ℕ) else 1) ∧
    (238 ≤ ∑ i ∈ range (3*l), if iterar i x%2=iterar (2*l+i) x%2 then (0:ℕ) else 1) := by
  have h : Tercios l x (iterar l x) (iterar (2*l) x) :=
    ⟨hl,rfl,by rw [←sumar,two_mul],by rw [←sumar,show 2*l+l=3*l by omega,hv],hd.symm⟩
  have ht := tercio_fase hV h hp hm hc
  have hu : 238≤desacuerdos (3*l) x (iterar (2*l) x) := by
    rw [show desacuerdos (3*l) x (iterar (2*l) x)=desacuerdos (3*l) (iterar (2*l) x) x
      by unfold desacuerdos; omega,h.sigue.sigue.total]
    rw [h.total] at ht
    omega
  rw [cantidad_desacuerdos] at ht hu
  simp only [sumar l,sumar (2*l)]
  exact ⟨ht,hu⟩

#check giro_tercio
#print axioms tercio_minimo
#print axioms tercio_fase
#print axioms giro_tercio
end Camaleonas
