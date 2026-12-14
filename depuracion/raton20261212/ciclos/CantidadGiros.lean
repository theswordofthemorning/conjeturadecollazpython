/- Doble conteo en todas las fases, incluso si el tramo da varias vueltas.
   Los giros de poca distancia forman un conjunto de cardinal acotado. -/
import OrdenGiro
namespace Camaleonas
open Salidas Finset

variable {n x y B R S b : ℕ}

def fasesBajas (n x B : ℕ) := (range n).filter fun i => iterar i x < 2^B
def girosCercanos (n x S : ℕ) :=
  (range n).filter fun i => desacuerdos n x (iterar i x) ≤ S

theorem suma_todas_fases (hr : Rotacion n x y) (L : ℕ) :
    ∑ i ∈ range n, desacuerdos L (iterar i x) (iterar i y) = L*desacuerdos n x y := by
  simp only [cantidad_desacuerdos]
  rw [sum_comm]
  have he (j : ℕ) :
      (∑ i ∈ range n, if iterar j (iterar i x)%2=iterar j (iterar i y)%2 then (0:ℕ) else 1)
        = desacuerdos n x y := by
    rw [←(girar_sin_tope hr j).2,cantidad_desacuerdos]
    apply sum_congr rfl
    intro i _
    rw [←sumar,←sumar,add_comm i j,sumar,sumar]
  simp only [he,sum_const,card_range,smul_eq_mul,cantidad_desacuerdos]

theorem cantidad_bajas (hr : Rotacion n x y)
    (hR : 3^(desacuerdos n x y/2)≤2^R) (B t : ℕ) :
    (fasesBajas n x B).card*(t+1) ≤ plazoD (B+R) t * desacuerdos n x y := by
  let L := plazoD (B+R) t
  let d := fun i => desacuerdos L (iterar i x) (iterar i y)
  have hp (i : ℕ) (hi : i ∈ fasesBajas n x B) : t+1 ≤ d i := by
    obtain ⟨hg,he⟩ := girar_sin_tope hr i
    have hx := (mem_filter.mp hi).2
    have hy := razon_bits hg (by rw [he]; exact hR) hx
    have hu : iterar i x<2^(B+R) :=
      hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    apply Nat.lt_of_not_ge
    intro hd
    exact Nat.lt_irrefl L (plazo_desacuerdos hu hy hd (girar_sin_tope hg L).1.distinta)
  have ha := sum_le_sum hp
  rw [sum_const,smul_eq_mul] at ha
  have hb : ∑ i ∈ fasesBajas n x B, d i ≤ ∑ i ∈ range n, d i :=
    sum_le_sum_of_subset (filter_subset _ _)
  exact (ha.trans hb).trans_eq (suma_todas_fases hr L)

theorem cercanos_bajos (hn : 0<n) (hv : iterar n x=x) (hx : x<2^b)
    (hS : 3^(S/2)≤2^R) : girosCercanos n x S ⊆ fasesBajas n x (b+R) := by
  intro i hi
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  by_cases he : x=iterar i x
  · rw [←he]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hr : Rotacion n x (iterar i x) := ⟨hn,hv,⟨i,rfl⟩,he⟩
  exact razon_bits hr ((Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hs)).trans hS) hx

theorem cuenta_cercanos (hr : Rotacion n x y) (hx : x<2^b)
    (hS : 3^(S/2)≤2^R) {U : ℕ} (hU : 3^(desacuerdos n x y/2)≤2^U) :
    (girosCercanos n x S).card ≤ (b+R+U)*desacuerdos n x y := by
  have hb := cantidad_bajas hr hU (b+R) 0
  rw [plazoD,Nat.mul_one] at hb
  exact (card_le_card (cercanos_bajos hr.longitud hr.vuelta hx hS)).trans hb

theorem mismos_giros (hn : 0<n) (hv : iterar n x=x) (i S : ℕ) :
    girosCercanos n (iterar i x) S=girosCercanos n x S := by
  ext h
  simp only [girosCercanos,mem_filter]
  have he : iterar h (iterar i x)=iterar i (iterar h x) := by rw [←sumar,←sumar,add_comm]
  rw [he]
  by_cases hh : x=iterar h x
  · rw [←hh]
    have hz (z : ℕ) : desacuerdos n z z=0 := by simp [cantidad_desacuerdos]
    rw [hz,hz]
  have hr : Rotacion n x (iterar h x) := ⟨hn,hv,⟨h,rfl⟩,hh⟩
  rw [(girar_sin_tope hr i).2]

theorem cerca_minimo (hn : 0<n) (hv : iterar n x=x) (hx : x<2^b)
    (hmin : ∀ i, 0 < i → i<n → iterar i x≠x) (hS : 3^(S/2)≤2^R) :
    (girosCercanos n x S).card ≤ max 1 ((b+R+R)*S) := by
  by_cases he : ∃ i ∈ girosCercanos n x S, i≠0
  · obtain ⟨i,hi,hi0⟩ := he
    obtain ⟨hit,hs⟩ := mem_filter.mp hi
    have hr : Rotacion n x (iterar i x) :=
      ⟨hn,hv,⟨i,rfl⟩,(hmin i (by omega) (mem_range.mp hit)).symm⟩
    have hu := (Nat.pow_le_pow_right (by decide : 0<3) (Nat.div_le_div_right hs)).trans hS
    exact ((cuenta_cercanos hr hx hS hu).trans (Nat.mul_le_mul_left _ hs)).trans (le_max_right _ _)
  have hc : girosCercanos n x S ⊆ {0} := by
    intro i hi
    exact mem_singleton.mpr (by by_contra hh; exact he ⟨i,hi,hh⟩)
  exact (card_le_card hc).trans (by rw [card_singleton]; exact le_max_left _ _)

theorem cercanos_rhin (hR : CotaRhin) (hn : 2≤n) (hp : 0<x) (hv : iterar n x=x)
    (hmin : ∀ i, 0 < i → i<n → iterar i x≠x) (S : ℕ) :
    (girosCercanos n x S).card ≤ max 1 ((15*(n.log2+1)+2*siguienteAncho (S/2))*S) := by
  have hn' : 0<n := by omega
  obtain ⟨i,hi,hm⟩ := indice_minimo hn' hv
  have hv' : iterar n (iterar i x)=iterar i x := by rw [←sumar,add_comm,sumar,hv]
  have ht (j : ℕ) (hj : 0<j) (hjn : j<n) : iterar j (iterar i x)≠iterar i x := by
    have hr : Rotacion n x (iterar j x) := ⟨hn',hv,⟨j,rfl⟩,(hmin j hj hjn).symm⟩
    rw [←sumar,add_comm,sumar]
    exact (girar_sin_tope hr i).1.distinta.symm
  have hl := minimo_por_rhin hR hn (PasoGiro.iterado_positivo hp i) hv' hm
  have hh := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide : 15≠0)
  rw [←Nat.pow_mul,Nat.mul_comm (n.log2+1)] at hh
  rw [←mismos_giros hn' hv i,two_mul,←Nat.add_assoc]
  exact cerca_minimo hn' hv' (hl.trans_lt hh) ht (crece_ancho _)

#print axioms suma_todas_fases
#print axioms cantidad_bajas
#print axioms cuenta_cercanos
#print axioms mismos_giros
#print axioms cercanos_rhin
end Camaleonas
