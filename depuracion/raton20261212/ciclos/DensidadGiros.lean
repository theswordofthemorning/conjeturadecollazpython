/- Se cuentan giros propios entre los n-1 posibles. Las fracciones no
   son frecuencias empíricas de órbitas que convergen. -/
import EscalasGiro
namespace Camaleonas
open Salidas Finset Copa

theorem duplicar_escala {f : ℕ → ℕ} {L l : ℕ} (base : f L<2^L)
    (doble : ∀ i, f (i+1)≤2*f i) (hl : L≤l) : f l<2^l := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction i with
  | zero => exact base
  | succ i ih =>
    rw [←Nat.add_assoc,pow_succ']
    exact (doble _).trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

def propiosCercanos (n x S : ℕ) := (girosCercanos n x S).erase 0

structure CicloPropio (n x : ℕ) : Prop where
  largo : 2≤n
  positivo : 0<x
  vuelta : iterar n x=x
  fuera : ¬Llega x
  minimo : ∀ i, 0 < i → i<n → iterar i x≠x

variable {n x L S U D : ℕ}

theorem proporcion_giros (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x)
    (he : EscalaGiro L U) (hs : S≤U) (hd : 0<D)
    (hb : D*((15*(L+1)+2*siguienteAncho (S/2))*S)<2^L) :
    D*(propiosCercanos n x S).card<n-1 := by
  have hn := hc.largo
  by_cases ht : (propiosCercanos n x S).Nonempty
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨hi0,hg⟩ := mem_erase.mp hi
    obtain ⟨hi,hcerca⟩ := mem_filter.mp hg
    have hr : Rotacion n x (iterar i x) :=
      ⟨by omega,hc.vuelta,⟨i,rfl⟩,(hc.minimo i (by omega) (mem_range.mp hi)).symm⟩
    have hp := he.desde_fase hV hr hc.positivo hc.fuera (hcerca.trans hs)
    have hl := (Nat.le_log2 (by omega : n≠0)).mpr hp
    have hh := cercanos_rhin hR hn hc.positivo hc.vuelta hc.minimo S
    have hz : 0 ∈ girosCercanos n x S := by
      simp [girosCercanos,cantidad_desacuerdos,iterar,show 0<n by omega]
    have hj := card_erase_add_one hz
    have hi' : 0<(propiosCercanos n x S).card := card_pos.mpr ⟨i,mem_erase.mpr ⟨hi0,hg⟩⟩
    let f := fun l => D*((15*(l+1)+2*siguienteAncho (S/2))*S)
    have hw : f n.log2<2^n.log2 := by
      apply duplicar_escala hb _ hl
      intro j
      dsimp [f]
      rw [mul_left_comm 2 D,←mul_assoc 2]
      exact Nat.mul_le_mul_left D (Nat.mul_le_mul_right S (by omega))
    have hv : D*(girosCercanos n x S).card<n := by
      apply Nat.lt_of_le_of_lt _ (hw.trans_le (Nat.log2_self_le (by omega : n≠0)))
      apply Nat.mul_le_mul_left
      unfold propiosCercanos at hi'
      omega
    rw [←hj,Nat.mul_succ] at hv
    unfold propiosCercanos
    omega
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty,mul_zero]
  omega

def DistribucionGiros (n x : ℕ) : Prop :=
  1000000000000*(propiosCercanos n x 100).card<n-1 ∧
  3700000000*(propiosCercanos n x 1000).card<n-1 ∧
  420000*(propiosCercanos n x 10000).card<n-1 ∧
  640*(propiosCercanos n x 65536).card<n-1 ∧
  2*(propiosCercanos n x 200000).card<n-1

theorem distribucion_giros (hV : Verificacion71) (hR : CotaRhin) (hc : CicloPropio n x) :
    DistribucionGiros n x := by
  exact ⟨proporcion_giros hV hR hc escala_57 (by decide) (by decide) (by decide +kernel),
    proporcion_giros hV hR hc escala_53 (by decide) (by decide) (by decide +kernel),
    proporcion_giros hV hR hc escala_46 (by decide) (by decide) (by decide +kernel),
    proporcion_giros hV hR hc escala_42 (by decide) (by decide) (by decide +kernel),
    proporcion_giros hV hR hc escala_37 (by decide) (by decide) (by decide +kernel)⟩

#print axioms proporcion_giros
#print axioms distribucion_giros
#print DistribucionGiros
end Camaleonas
