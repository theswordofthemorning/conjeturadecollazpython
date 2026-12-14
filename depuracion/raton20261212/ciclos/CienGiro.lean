/- El peso exacto de llegada descarta hasta 98 cambios. -/
import DuracionCierre
namespace Camaleonas
open Salidas Copa TresUnos

def candidatosCierre (P : ℕ) :=
  ((List.range 26).map (fun i => i+1)).filter fun h =>
    !(decide ((1185+2*h+1)*totalCierre P h < 1000*2^65 ∧
               (80+2*h+1)*totalCierre P h < 1000*umbralLargo))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem tabla_cierre :
    candidatosCierre 49=[] ∧ candidatosCierre 50=List.range' 7 6 := by
  decide +kernel

variable {h x n m : ℕ}

theorem GiroAlMinimo.indice_cierre (c : GiroAlMinimo n h m) (hhn : h≤n)
    (ht : h≤26) (P : ℕ) (hP : 8≤P) (hd : desacuerdos n m (iterar h m)≤2*P) :
    h ∈ candidatosCierre P := by
  have hh := c.corto
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_map.mpr
    exact ⟨h-1,List.mem_range.mpr (by omega),by omega⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hv
  obtain ⟨u,hu,hr,hp,hm,he⟩ := c.previo hhn
  have duracion {b : ℕ} (hb : m<2^b) :
      1000*n≤(b+2*h+1)*totalCierre P h :=
    duracion_cierre P hP hr c.corto ht hp (hu.le.trans hm) (he.le.trans hd) (hu.trans_lt hb)
  obtain ⟨ha,hb⟩ := of_decide_eq_true hv
  have hn : n<2^65 := Nat.lt_of_mul_lt_mul_left ((duracion c.techo).trans_lt ha)
  have hm' := techo_minimo c.rot c.pocos c.menor hn
  have hl : n<umbralLargo := Nat.lt_of_mul_lt_mul_left ((duracion hm').trans_lt hb)
  exact Nat.not_lt_of_le (minimo_periodo_cien c.rot c.pocos c.piso c.menor) hl

theorem lista_cierre (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (P : ℕ) (hP : 8≤P) (hp : P≤50)
    (hs : desacuerdos n x (iterar h x)≤2*P) :
    min h (n-h) ∈ candidatosCierre P := by
  have hd : desacuerdos n x (iterar h x)≤100 := by omega
  obtain ⟨m,hg,he⟩ := orientar_cien hV hR hc hh ht hd
  have := lista_retorno_cien hV hR hc hh ht hd
  exact hg.indice_cierre (by omega) (by omega) P hP (he.le.trans hs)

theorem cien_giro (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) : 100≤desacuerdos n x (iterar h x) := by
  by_contra! hs
  have hp := paridad_rotacion (hc.rotacion hh ht)
  have hl := lista_cierre hV hR hc hh ht 49 (by decide) (by decide) (by omega)
  rw [tabla_cierre.1] at hl
  exact List.not_mem_nil hl

theorem seis_distancias (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤100) :
    7≤min h (n-h) ∧ min h (n-h)≤12 := by
  have hl := lista_cierre hV hR hc hh ht 50 (by decide) (by decide) hs
  rw [tabla_cierre.2] at hl
  simp only [List.mem_range'] at hl
  obtain ⟨i,hi,he⟩ := hl
  omega

#check cien_giro
#check seis_distancias
#print axioms tabla_cierre
#print axioms GiroAlMinimo.indice_cierre
#print axioms lista_cierre
#print axioms cien_giro
#print axioms seis_distancias
end Camaleonas
