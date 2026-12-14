/- Familia de umbrales diádicos para todos los desplazamientos. -/
import GirosPropios
namespace Camaleonas
open Salidas

theorem plazo_escalas {r t l L : ℕ} (h : plazoD (15*(L+1)+r) t < 2^L) (hl : L≤l) :
    plazoD (15*(l+1)+r) t < 2^l := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction i with
  | zero => exact h
  | succ i ih =>
    have hh := plazo_doble t (15*(L+i+1)+r)
    have ht := Nat.le_trans (plazo_mono (by omega :
      15*(L+(i+1)+1)+r≤2*(15*(L+i+1)+r)) (Nat.le_refl _)) hh
    rw [←Nat.add_assoc,Nat.pow_succ']
    exact Nat.lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem supera_plazo (hR : CotaRhin) {n x y L r t : ℕ} (hr : Rotacion n x y) (hx : 0<x)
    (hL : 1≤L) (hn : 2^L≤n) (ht : 3^(t/2)≤2^r)
    (hf : plazoD (15*(L+1)+r) t<2^L) : t<desacuerdos n x y := by
  obtain ⟨i,hi,hm⟩ := indice_minimo hr.longitud hr.vuelta
  obtain ⟨ha,hb⟩ := girar_par hr i (Nat.le_of_lt hi)
  have h2 : 2≤n := (Nat.pow_le_pow_right (by decide : 0<2) hL).trans hn
  have hp := minimo_por_rhin hR h2 (PasoGiro.iterado_positivo hx i) ha.vuelta hm
  have hh := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide : 15≠0)
  rw [←Nat.pow_mul,Nat.mul_comm (n.log2+1)] at hh
  apply Nat.lt_of_not_ge
  intro hd
  rw [←hb] at hd
  have hz := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (Nat.div_le_div_right hd)) ht
  have hw := plazo_ciclo ha (Nat.lt_of_le_of_lt hp hh) hz
  have hu := Nat.lt_of_lt_of_le hw (plazo_mono (Nat.le_refl _) hd)
  have hl := (Nat.le_log2 (by omega : n≠0)).mpr hn
  exact Nat.not_lt_of_le (Nat.log2_self_le (by omega : n≠0)) (Nat.lt_trans hu (plazo_escalas hf hl))

set_option maxRecDepth 4096 in
theorem ciento_treinta_cuatro (hR : CotaRhin) {n x y : ℕ}
    (hr : Rotacion n x y) (hx : 0<x) (hn : 2^100≤n) : 134≤desacuerdos n x y := by
  have ht := supera_plazo (t:=132) (r:=105) hR hr hx (by decide) hn
    (by decide +kernel) (by decide +kernel)
  have := paridad_rotacion hr
  omega

theorem plazo_media_vuelta {n x y b r : ℕ} (hr : Rotacion (2*n) x y)
    (hh : iterar n x=y) (hx : x<2^b) (hs : 3^(desacuerdos (2*n) x y/2)≤2^r) :
    n<plazoD (b+r) (desacuerdos (2*n) x y/2) := by
  have hu := Nat.le_trans (cociente_rotacion hr)
    (Nat.mul_le_mul hs (show x+1≤2^b by omega))
  rw [Nat.mul_comm (2^r),←Nat.pow_add] at hu
  have hy : iterar n y=x := by rw [←hh,←sumar,←two_mul,hr.vuelta]
  have he := desacuerdos_suma n n x y
  rw [hh,hy,←two_mul] at he
  have hc : desacuerdos n x y=desacuerdos n y x := by unfold desacuerdos; omega
  have hd : desacuerdos n x y≤desacuerdos (2*n) x y/2 := by omega
  exact plazo_desacuerdos (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    hu hd (by rw [hh,hy]; exact hr.distinta.symm)

#print axioms supera_plazo
#print axioms ciento_treinta_cuatro
#print axioms plazo_media_vuelta
end Camaleonas
