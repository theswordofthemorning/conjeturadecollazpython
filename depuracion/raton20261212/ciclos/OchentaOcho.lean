/- La vuelta empieza h pasos antes del mínimo. Se orienta el giro
   para que h sea la distancia al extremo más próximo. -/
import PisoPeso
import TablasPeso
namespace Camaleonas
open Salidas Copa TresUnos

variable {h x n m : ℕ}

theorem inverso_corto (hv : iterar n x=x) (hh : h≤n) :
    desacuerdos n x (iterar (min h (n-h)) x)=desacuerdos n x (iterar h x) := by
  by_cases ht : h≤n-h
  · rw [min_eq_left ht]
  rw [min_eq_right (by omega : n-h≤h)]
  by_cases he : x=iterar h x
  · have hu : iterar (n-h) x=x := by
      conv => lhs; arg 2; rw [he]
      rw [←sumar,Nat.add_sub_of_le hh,hv]
    rw [hu,←he]
  have hr : Rotacion n x (iterar h x) :=
    ⟨by omega,hv,⟨h,rfl⟩,he⟩
  have hu := (girar_sin_tope hr (n-h)).2
  rw [←sumar,Nat.add_sub_of_le hh,hv,desacuerdos_sim] at hu
  exact hu

structure GiroAlMinimo (n h m : ℕ) : Prop where
  corto : 0<h
  tope : h≤5264
  rot : Rotacion n m (iterar h m)
  piso : 2^71≤m
  menor : ∀ i, m≤ iterar i m
  techo : m<2^1185
  pocos : desacuerdos n m (iterar h m)≤100

set_option exponentiation.threshold 1200 in
theorem orientar_cien (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤100) :
    ∃ m, GiroAlMinimo n (min h (n-h)) m ∧
      desacuerdos n m (iterar (min h (n-h)) m)=desacuerdos n x (iterar h x) := by
  obtain ⟨_,hn,hd⟩ := intervalo_cien hV hR hc hh ht hs
  let d := min h (n-h)
  have hr := hc.rotacion (by unfold d; omega : 0<d) (by unfold d; omega)
  obtain ⟨i,hi,hm⟩ := indice_minimo hr.longitud hc.vuelta
  obtain ⟨hg,he⟩ := girar_par hr i hi.le
  have hy : iterar i (iterar d x)=iterar d (iterar i x) := by rw [←sumar,add_comm,sumar]
  rw [hy] at hg he
  have hz := he.trans (inverso_corto hc.vuelta ht.le)
  have hp := PasoGiro.iterado_positivo hc.positivo i
  have h0 : 2^71≤ iterar i x := by
    by_contra! hb
    exact hc.fuera ((Copa.avanza x i).mp (hV _ hp hb))
  have hm' := minimo_por_rhin hR hc.largo hp hg.vuelta hm
  have hu := Nat.pow_lt_pow_left hn (by decide : 15≠0)
  rw [←pow_mul] at hu
  exact ⟨iterar i x,⟨by omega,by omega,hg,h0,hm,hm'.trans_lt hu,hz.le.trans hs⟩,hz⟩

theorem GiroAlMinimo.previo (c : GiroAlMinimo n h m) (hhn : h≤n) :
    ∃ u, iterar h u=m ∧ Rotacion n u (iterar h u) ∧ PisoVentana u ∧ m≤u ∧
      desacuerdos n u (iterar h u)=desacuerdos n m (iterar h m) := by
  obtain ⟨hr,he⟩ := girar_sin_tope c.rot (n-h)
  have hy : iterar (n-h) (iterar h m)=iterar h (iterar (n-h) m) := by rw [←sumar,add_comm,sumar]
  rw [hy] at hr he
  refine ⟨iterar (n-h) m,?_,hr,?_,c.menor _,he⟩
  · rw [←sumar,Nat.sub_add_cancel hhn,c.rot.vuelta]
  intro j
  rw [←sumar]
  exact c.piso.trans (c.menor _)

theorem GiroAlMinimo.indice (c : GiroAlMinimo n h m) (hhn : h≤n) (P : ℕ)
    (hd : desacuerdos n m (iterar h m)≤2*P) : min h 128 ∈ candidatosPeso P := by
  have ht := c.corto
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_map.mpr
    exact ⟨min h 128-1,List.mem_range.mpr (by omega),by omega⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hv
  obtain ⟨u,hu,hr,hp,hm,he⟩ := c.previo hhn
  have duracion {b : ℕ} (hb : m<2^b) :
      1000*n≤(b+2*h+1)*precioParejas P (min h 128) P :=
    duracion_corta P hr c.corto c.tope hp (hu.le.trans hm) (he.le.trans hd) (hu.trans_lt hb)
  obtain ⟨ha,hb⟩ := si_descarta c.tope hv
  have hn : n<2^65 := Nat.lt_of_mul_lt_mul_left ((duracion c.techo).trans_lt ha)
  have hm' := techo_minimo c.rot c.pocos c.menor hn
  have hl : n<umbralLargo := Nat.lt_of_mul_lt_mul_left ((duracion hm').trans_lt hb)
  exact Nat.not_lt_of_le (minimo_periodo_cien c.rot c.pocos c.piso c.menor) hl

theorem lista_cien (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤100) :
    (6≤min h (n-h) ∧ min h (n-h)≤75) ∨ min h (n-h)=78 := by
  obtain ⟨m,hg,he⟩ := orientar_cien hV hR hc hh ht hs
  have hl := hg.indice (by omega) 50 (he.le.trans hs)
  rw [tabla_parejas.2.2.2.2.2.2.2] at hl
  simp only [List.mem_append,List.mem_range',List.mem_singleton] at hl
  rcases hl with ⟨i,hi,heq⟩|hl <;> omega

theorem lista_peso (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (P : ℕ) (hp : P≤50) (hs : desacuerdos n x (iterar h x)≤2*P) :
    min h (n-h) ∈ candidatosPeso P := by
  have hd : desacuerdos n x (iterar h x)≤100 := by omega
  obtain ⟨m,hg,he⟩ := orientar_cien hV hR hc hh ht hd
  have hl := hg.indice (by omega) P (he.le.trans hs)
  have := lista_cien hV hR hc hh ht hd
  rwa [min_eq_left (by omega : min h (n-h)≤128)] at hl

theorem lista_ochenta_ocho (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤88) :
    (13≤min h (n-h) ∧ min h (n-h)≤29) ∨ min h (n-h)=32 := by
  have hl := lista_peso hV hR hc hh ht 44 (by decide) hs
  rw [tabla_parejas.2.1] at hl
  simp only [List.mem_append,List.mem_range',List.mem_singleton] at hl
  rcases hl with ⟨i,hi,heq⟩|hl <;> omega

theorem ochenta_ocho (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) : 88≤desacuerdos n x (iterar h x) := by
  by_contra! hs
  have hp := paridad_rotacion (hc.rotacion hh ht)
  have hl := lista_peso hV hR hc hh ht 43 (by decide) (by omega)
  rw [tabla_parejas.1] at hl
  exact List.not_mem_nil hl

#check ochenta_ocho
#check lista_ochenta_ocho
#check lista_cien
#print axioms inverso_corto
#print axioms orientar_cien
#print axioms GiroAlMinimo.indice
#print axioms lista_peso
#print axioms lista_cien
#print axioms lista_ochenta_ocho
#print axioms ochenta_ocho
end Camaleonas
