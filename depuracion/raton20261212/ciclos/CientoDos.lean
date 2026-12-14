/- El coste de los tramos descendentes excluye las seis distancias
   que quedaban para cien desacuerdos. -/
import DuracionAjustada
namespace Camaleonas
open Salidas Copa TresUnos

def descartaAjustado (h : ℕ) :=
  let v := totalAjustado 50 h
  (2*1185+3*h+3)*v<2000*2^65 ∧
  (2*80+3*h+3)*v<2000*topeOchenta ∧
  (2*76+3*h+3)*v<2000*umbralLargo

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem tabla_ajustada (h : ℕ) (hh : 7≤h) (ht : h≤12) : descartaAjustado h := by
  unfold descartaAjustado
  have : h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {h n x m : ℕ}

theorem GiroAlMinimo.excluir_cien (c : GiroAlMinimo n h m) (hhn : h≤n)
    (hh : 7≤h) (ht : h≤12) : False := by
  obtain ⟨u,hu,hr,hp,hm,he⟩ := c.previo hhn
  have duracion {b : ℕ} (hb : m<2^b) :
      2000*n≤(2*b+3*h+3)*totalAjustado 50 h :=
    duracion_ajustada 50 (by decide) hr c.corto (by omega) hp (hu.le.trans hm)
      (he.le.trans c.pocos) (hu.trans_lt hb)
  obtain ⟨ha,hb,hd⟩ := tabla_ajustada h hh ht
  have hn : n<2^65 := Nat.lt_of_mul_lt_mul_left ((duracion c.techo).trans_lt ha)
  have hm' := techo_minimo c.rot c.pocos c.menor hn
  have hn' : n<topeOchenta := Nat.lt_of_mul_lt_mul_left ((duracion hm').trans_lt hb)
  have hm'' := techo_76 c.rot c.pocos c.menor hn'
  have hl : n<umbralLargo := Nat.lt_of_mul_lt_mul_left ((duracion hm'').trans_lt hd)
  exact Nat.not_lt_of_le (minimo_periodo_cien c.rot c.pocos c.piso c.menor) hl

theorem ciento_dos (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) : 102≤desacuerdos n x (iterar h x) := by
  by_contra! hs
  have hp := paridad_rotacion (hc.rotacion hh ht)
  have hd : desacuerdos n x (iterar h x)≤100 := by omega
  obtain ⟨m,hg,_⟩ := orientar_cien hV hR hc hh ht hd
  obtain ⟨h1,h2⟩ := seis_distancias hV hR hc hh ht hd
  exact hg.excluir_cien (by omega) h1 h2

#check ciento_dos
#print axioms tabla_ajustada
#print axioms GiroAlMinimo.excluir_cien
#print axioms ciento_dos
end Camaleonas
