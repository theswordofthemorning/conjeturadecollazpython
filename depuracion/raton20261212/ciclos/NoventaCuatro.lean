/- Los giros con pocos desacuerdos usan primero la cota por parejas
   y después la altura del punto de llegada. -/
import OchentaOcho
import TablaRetorno
namespace Camaleonas
open Salidas Copa TresUnos

variable {h x n m : ℕ}

theorem GiroAlMinimo.indice_retorno (c : GiroAlMinimo n h m) (hhn : h≤n)
    (ht : h≤78) (P : ℕ) (hd : desacuerdos n m (iterar h m)≤2*P) :
    h ∈ candidatosRetorno P := by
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
      1000*n≤(b+2*h+1)*(precioRetorno P h P+1000*maximoCola) :=
    duracion_con_retorno P hr c.corto c.tope hp (hu.le.trans hm) (he.le.trans hd) (hu.trans_lt hb)
  unfold descartaRetorno at hv
  dsimp only at hv
  obtain ⟨ha,hb⟩ := of_decide_eq_true hv
  have hn : n<2^65 := Nat.lt_of_mul_lt_mul_left ((duracion c.techo).trans_lt ha)
  have hm' := techo_minimo c.rot c.pocos c.menor hn
  have hl : n<umbralLargo := Nat.lt_of_mul_lt_mul_left ((duracion hm').trans_lt hb)
  exact Nat.not_lt_of_le (minimo_periodo_cien c.rot c.pocos c.piso c.menor) hl

theorem lista_retorno (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (P : ℕ) (hp : P≤50) (hs : desacuerdos n x (iterar h x)≤2*P) :
    min h (n-h) ∈ candidatosRetorno P := by
  have hd : desacuerdos n x (iterar h x)≤100 := by omega
  obtain ⟨m,hg,he⟩ := orientar_cien hV hR hc hh ht hd
  have := lista_cien hV hR hc hh ht hd
  exact hg.indice_retorno (by omega) (by omega) P (he.le.trans hs)

theorem noventa_cuatro (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) : 94≤desacuerdos n x (iterar h x) := by
  by_contra! hs
  have hp := paridad_rotacion (hc.rotacion hh ht)
  have hl := lista_retorno hV hR hc hh ht 46 (by decide) (by omega)
  rw [tabla_retorno.1] at hl
  exact List.not_mem_nil hl

theorem lista_noventa_cuatro (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤94) :
    8≤min h (n-h) ∧ min h (n-h)≤16 := by
  have hl := lista_retorno hV hR hc hh ht 47 (by decide) hs
  rw [tabla_retorno.2.1] at hl
  simp only [List.mem_range'] at hl
  obtain ⟨i,hi,he⟩ := hl
  omega

theorem lista_retorno_cien (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤100) :
    6≤min h (n-h) ∧ min h (n-h)≤26 := by
  have hl := lista_retorno hV hR hc hh ht 50 (by decide) hs
  rw [tabla_retorno.2.2.2.2] at hl
  simp only [List.mem_range'] at hl
  obtain ⟨i,hi,he⟩ := hl
  omega

#check noventa_cuatro
#check lista_noventa_cuatro
#check lista_retorno_cien
#print axioms GiroAlMinimo.indice_retorno
#print axioms lista_retorno
#print axioms noventa_cuatro
#print axioms lista_noventa_cuatro
#print axioms lista_retorno_cien
end Camaleonas
