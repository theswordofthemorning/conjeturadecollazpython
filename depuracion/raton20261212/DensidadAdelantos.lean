/- Los adelantos de los centros sobre una órbita inyectiva tienen densidad cero. -/
import Representantes
import DesfaseInverso

namespace Extensiones
open Salidas TresUnos Finset

theorem misma_ventaja {x b c h k : ℕ} (hi : Function.Injective (fun j => iterar j x))
    (hb : Adelantada x b h) (hc : Adelantada x c k) (he : Comparten b c) : h=k := by
  obtain ⟨t,ht⟩ := hb
  obtain ⟨u,hu⟩ := hc
  obtain ⟨m,hm⟩ := he
  have ha := desplazar ht (k+u+m)
  have hg := desplazar hu (h+t+m)
  have hh : iterar (h+t+(k+u+m)) (U b)=iterar (h+t+(k+u+m)) (U c) :=
    congrArg Prod.fst (conservar (by omega : m≤h+t+(k+u+m)) hm)
  rw [show k+u+(h+t+m)=h+t+(k+u+m) by omega] at hg
  have := hi (ha.trans (hh.trans hg.symm))
  omega

theorem grande_al_salir {h b : ℕ} (hh : h<b) : 2^(b-1)≤ iterar h (U b) := by
  have hn : 4^(b-1)≤U b := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 1≤b)
    rw [Nat.add_comm] at hk
    have hg := nueve (k+1)
    rw [Nat.pow_succ] at hg
    have := Nat.pow_le_pow_left (by decide : 4≤9) k
    rw [hk,Nat.add_sub_cancel]
    omega
  have hs : 2^(b-1)≤ iterar h (U b) := by
    have hg := (PodaM.intervalo h (U b)).1
    have hv := Nat.le_mul_of_pos_left (U b) (Nat.pow_pos (by decide : 0<3) (n:=peso h (U b)))
    have hl := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h+(b-1)≤2*(b-1))
    rw [Nat.pow_add,Nat.pow_mul] at hl
    exact Nat.le_of_mul_le_mul_left (hl.trans (hn.trans (hv.trans hg))) (Nat.two_pow_pos h)
  exact hs

noncomputable section
open scoped Classical

def cabezas (H : ℕ) := (range H).filter fun b => 0<b ∧ Principal b
def fechas_antes (x H : ℕ) :=
  (range H).filter fun h => ∃ b, 0<b ∧ Adelantada x b h
def bajas (x H : ℕ) :=
  (range H).filter fun h => ∃ b, 0<b ∧ b<H ∧ Adelantada x b h
def altas (x H B : ℕ) := (range H).filter (HayAlta x B)

theorem contar_bajas {x : ℕ} (hi : Function.Injective (fun j => iterar j x)) (H : ℕ) :
    (bajas x H).card ≤ (cabezas H).card := by
  have he (h : ℕ) (hh : h ∈ bajas x H) :
      ∃ i, i ∈ cabezas H ∧ ∃ b, Adelantada x b h ∧ Comparten i b := by
    obtain ⟨_,b,hb,hl,ha⟩ := mem_filter.mp hh
    obtain ⟨i,hp,hu,hc,hm⟩ := representante hb
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hc⟩,b,ha,hm⟩
  apply card_le_card_of_injOn (fun h => if hh : h ∈ bajas x H then (he h hh).choose else 0)
  · intro h hh
    simp only [dif_pos (show h ∈ bajas x H from hh)]
    exact (he h hh).choose_spec.1
  intro h hh k hk ht
  simp only [dif_pos (show h ∈ bajas x H from hh),dif_pos (show k ∈ bajas x H from hk)] at ht
  obtain ⟨b,hb,j,hj⟩ := (he h hh).choose_spec.2
  obtain ⟨c,hc,hm⟩ := (he k hk).choose_spec.2
  rw [ht] at hj
  exact misma_ventaja hi hb hc (unir ⟨j,hj.symm⟩ hm)

theorem cubrir_adelantos {x : ℕ} (hi : Function.Injective (fun j => iterar j x))
    {H B : ℕ} (hh : B<H) :
    (fechas_antes x H).card ≤ (cabezas H).card + (altas x H B).card := by
  have hs : fechas_antes x H ⊆ bajas x H ∪ altas x H B := by
    intro h hu
    obtain ⟨hl,b,hb,ha⟩ := mem_filter.mp hu
    by_cases ho : b<H
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,b,hb,ho,ha⟩)
    have hk := mem_range.mp hl
    have hv := grande_al_salir (by omega : h<b)
    have := Nat.lt_two_pow_self (n:=b-1)
    exact mem_union_right _ (mem_filter.mpr ⟨hl,b,hb,by omega,ha⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (contar_bajas hi H) _))

theorem contar_altas {x : ℕ} (hi : Function.Injective (fun j => iterar j x))
    {D : ℕ} (hd : 0<D) :
    ∃ B, ∀ H, D*(altas x H B).card ≤ H+D := by
  obtain ⟨B,hB⟩ := separar_altas hi D
  refine ⟨B,?_⟩
  intro H
  have he : (altas x H B).card ≤ (range (H/D+1)).card := by
    apply card_le_card_of_injOn (fun h => h/D)
    · intro h hh
      have : h/D≤H/D := Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp (mem_filter.mp hh).1))
      exact mem_range.mpr (Nat.lt_succ_of_le this)
    intro h hh k hk hf
    change h/D=k/D at hf
    have hl := (mem_filter.mp hh).2
    have hr := (mem_filter.mp hk).2
    have hg := Nat.mod_add_div h D
    rw [hf] at hg
    have := Nat.mod_add_div k D
    have := Nat.mod_lt h hd
    have := Nat.mod_lt k hd
    rcases Nat.lt_trichotomy h k with hu|hu|hu
    · have := hB h k hu hl hr
      omega
    · exact hu
    have := hB k h hu hr hl
    omega
  rw [card_range] at he
  have hv := Nat.mul_le_mul_left D he
  rw [Nat.mul_add,Nat.mul_one] at hv
  have := Nat.mul_div_le H D
  omega

def DensidadNula (f : ℕ → ℕ) := ∀ m, ∃ N, ∀ H, N≤H → m*f H≤H

theorem densidad_adelantos {x : ℕ} (hi : Function.Injective (fun j => iterar j x))
    (hc : DensidadNula (fun H => (cabezas H).card)) :
    DensidadNula (fun H => (fechas_antes x H).card) := by
  intro m
  by_cases hm : m=0
  · exact ⟨0,by simp [hm]⟩
  obtain ⟨N,hN⟩ := hc (4*m)
  obtain ⟨B,hB⟩ := contar_altas hi (show 0<4*m by omega)
  refine ⟨N+B+4*m,?_⟩
  intro H hh
  have he := hN H (by omega)
  have ha := hB H
  have hx := Nat.mul_le_mul_left m (cubrir_adelantos hi (by omega : B<H))
  rw [Nat.mul_add] at hx
  change 4*m*(cabezas H).card ≤ H at he
  change m*(fechas_antes x H).card ≤ H
  rw [Nat.mul_assoc] at he ha
  omega

theorem progresion {x b : ℕ} (he : Copa.Junta x (U b))
    (hn : ¬Function.Injective (fun j => iterar j x)) :
    ∃ a p, 0<p ∧ ∀ k, Adelantada x b (a+p*k) := by
  obtain ⟨r,s,hs⟩ := he
  have hm : ∃ i j, i<j ∧ iterar i x=iterar j x := by
    by_contra h
    apply hn
    intro i j hh
    rcases Nat.lt_trichotomy i j with hd|hd|hd
    · exact False.elim (h ⟨i,j,hd,hh⟩)
    · exact hd
    exact False.elim (h ⟨j,i,hd,hh.symm⟩)
  obtain ⟨i,j,hj,hg⟩ := hm
  let p := j-i
  have hp : 0<p := by unfold p; omega
  have hu : iterar (r+i+p) x=iterar (r+i) x := by
    have := desplazar hg r
    rw [show r+i+p=j+r by unfold p; omega,Nat.add_comm r i]
    exact this.symm
  have hh := Nat.le_mul_of_pos_left r hp
  refine ⟨s+p*r-r,p,hp,?_⟩
  intro k
  refine ⟨r+i,?_⟩
  rw [show s+p*r-r+p*k+(r+i)=s+(i+p*(r+k)) by rw [Nat.mul_add]; omega,
    ←desplazar hs (i+p*(r+k)),←Nat.add_assoc]
  exact (vueltas_previa hu (r+k)).symm

theorem abundan {x a p b : ℕ} (hb : 0<b) (hp : 0<p) (ha : ∀ k, Adelantada x b (a+p*k)) :
    ¬DensidadNula (fun H => (fechas_antes x H).card) := by
  intro hn
  obtain ⟨N,hN⟩ := hn (p+1)
  let M := N+a+1
  let H := a+p*M
  have hl : M≤p*M := Nat.le_mul_of_pos_left _ hp
  have ht : M≤(fechas_antes x H).card := by
    conv => lhs; rw [←card_range M]
    apply card_le_card_of_injOn (fun k => a+p*k)
    · intro k hk
      have hh := Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left hh a),b,hb,ha k⟩
    intro k _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)
  have hh : (p+1)*(fechas_antes x H).card≤H := hN H (by unfold H; unfold M at *; omega)
  have := (Nat.mul_le_mul_left (p+1) ht).trans hh
  rw [Nat.add_mul,Nat.one_mul] at this
  unfold H at this
  unfold M at *
  omega

theorem caracterizar {x b : ℕ} (hb : 0<b) (he : Copa.Junta x (U b))
    (hc : DensidadNula (fun H => (cabezas H).card)) :
    Function.Injective (fun j => iterar j x) ↔ DensidadNula (fun H => (fechas_antes x H).card) := by
  refine ⟨fun hi => densidad_adelantos hi hc,?_⟩
  intro hn
  by_contra hi
  obtain ⟨_,_,hp,ha⟩ := progresion he hi
  exact abundan hb hp ha hn

end
end Extensiones

#print axioms Extensiones.misma_ventaja
#print axioms Extensiones.contar_bajas
#print axioms Extensiones.contar_altas
#print axioms Extensiones.densidad_adelantos
#print axioms Extensiones.progresion
#print axioms Extensiones.abundan
#print axioms Extensiones.caracterizar
