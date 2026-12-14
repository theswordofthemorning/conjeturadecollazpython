/- El plazo de una vuelta impone también un máximo al período cuando
   se conoce un giro cercano. Se elimina así n de varias conclusiones. -/
import TablaOrden
namespace Camaleonas
open Salidas Finset
variable {n x h S L : ℕ}

theorem bits_por_paso (S : ℕ) : 3^(S/2)≤2^S := by
  have ht : 3^(S/2) ≤ (2^2)^(S/2) := Nat.pow_le_pow_left (by decide) _
  rw [←pow_mul] at ht
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem plazo_segun_distancia (S : ℕ) (hS : 82≤S) :
    plazoD (15*(S-15+1)+S) S+(15*(S-15+1)+S)+32 < 2^(S-15) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hS
  clear hS
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    let b := 15*(82+i-15+1)+(82+i)
    let c := 15*(82+i.succ-15+1)+(82+i.succ)
    have he : c=b+16 := by unfold b c; omega
    have hh : siguienteAncho c≤2*b := by unfold siguienteAncho c b; omega
    have ht := (plazo_mono hh (Nat.le_refl (82+i))).trans (plazo_doble (82+i) b)
    change plazoD b (82+i)+b+32<2^(82+i-15) at ih
    change plazoD c (82+i).succ+c+32<2^(82+i.succ-15)
    rw [plazoD,show 82+i.succ-15=82+i-15+1 by omega,pow_succ]
    omega

theorem periodo_superior (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤S)
    (hl : 1≤L) (hf : plazoD (15*(L+1)+S) S<2^L) : n<2^L := by
  apply Nat.lt_of_not_ge
  intro he
  exact Nat.not_lt_of_le hs
    (supera_plazo hR (hc.rotacion hh ht) hc.positivo hl he (bits_por_paso S) hf)

theorem intervalo_cien (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤100) :
    2^57≤n ∧ n<2^79 ∧ min h (n-h)<5265 := by
  have hn := escala_57.desde_fase hV (hc.rotacion hh ht) hc.positivo hc.fuera
    (hs.trans (by decide : 100≤500))
  have hu := periodo_superior (L:=79) hR hc hh ht hs (by decide) (by decide +kernel)
  have hv := extremos_cien hV hR hc hh ht hs
  have hi := Nat.log2_self_le (by omega : n≠0)
  have hx : n.log2<79 := by
    by_contra! hg
    exact Nat.not_lt_of_le ((Nat.pow_le_pow_right (by decide) hg).trans hi) hu
  exact ⟨hn,hu,by omega⟩

theorem periodo_distancia (hR : CotaRhin) (hc : CicloPropio n x) (hS : 82≤S)
    (hh : 0<h) (ht : h<n) (hs : desacuerdos n x (iterar h x)≤S) : n<2^(S-15) :=
  periodo_superior hR hc hh ht hs (by omega) (by have := plazo_segun_distancia S hS; omega)

theorem cuenta_uniforme (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (S : ℕ) : (propiosCercanos n x S).card≤17*S^2 := by
  by_cases ht : (propiosCercanos n x S).Nonempty
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨hi0,hg⟩ := mem_erase.mp hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hg
    have hr := hc.rotacion (by omega : 0 < i) (mem_range.mp hi)
    have hS := (cualquier_fase hV hr hc.positivo hc.fuera (Or.inr hR)).trans hs
    have hu := periodo_distancia hR hc hS (by omega) (mem_range.mp hi) hs
    have hd := cercanos_rhin hR hc.largo hc.positivo hc.vuelta hc.minimo S
    have hn := hc.largo
    have hl : n.log2<S-15 := by
      by_contra! he
      have hb := Nat.log2_self_le (by omega : n≠0)
      exact Nat.not_lt_of_le ((Nat.pow_le_pow_right (by decide) he).trans hb) hu
    have h1 : 15*(n.log2+1)+2*siguienteAncho (S/2) ≤17*S := by unfold siguienteAncho; omega
    apply (card_le_card (erase_subset 0 (girosCercanos n x S))).trans
    apply hd.trans
    rw [pow_two,←mul_assoc]
    exact max_le (by have := Nat.mul_le_mul (by omega : 1≤17*S) (by omega : 1≤S); omega)
      (Nat.mul_le_mul_right S h1)
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
  exact Nat.zero_le _

#print axioms periodo_distancia
#print axioms intervalo_cien
#print axioms cuenta_uniforme
#check intervalo_cien
#check cuenta_uniforme
end Camaleonas
