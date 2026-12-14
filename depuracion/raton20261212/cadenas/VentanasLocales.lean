/- En la comparación a distancia h sólo interesan las diferencias de
   paridad y las reuniones. Un retorno hace malos todos los sitios futuros. -/
import EnsancheIntervalos
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset PasoGiro
variable {n k h x y b L : ℕ} {J : Finset (ℕ × ℕ)}

def Malo (x h t : ℕ) := Distinta x (iterar h x) t ∨ iterar t x=iterar t (iterar h x)

theorem reunion (he : iterar k x=iterar k y) (t : ℕ) (ht : k≤t) :
    iterar t x=iterar t y := by
  rw [←Nat.add_sub_of_le ht,sumar,sumar,he]

theorem area_local (hs : ConcentracionPesos) (r : ℕ) :
    ∃ A : ℕ, ∀ {n x b h : ℕ} {J : Finset (ℕ × ℕ)},
      0<x → x<2^b → J.card≤r → Variables (Malo x h) n J →
      n≤33*coste J+A*(b+h) := by
  obtain ⟨K,hK⟩ := hs r
  refine ⟨16+K,?_⟩
  intro n x b h J hx hb hr hc
  have hb' : 0<b := by by_contra! hw; simp [show b=0 by omega] at hb; omega
  let k := 32*coste J+16*(b+h)+K*(h+1)
  have hv : n≤k+coste J := by
    by_cases hl : k≤n
    · have he : iterar k x=iterar k (iterar h x) := by
        by_contra hd
        have ha : Variables (Distinta x (iterar h x)) k J :=
          fun t ht hh => hc t (ht.trans_le hl) (.inl hh)
        have hz := hb.trans_le (Nat.pow_le_pow_right (by decide) (show b≤b+h by omega))
        have hq : 32*coste J≤k := by unfold k; omega
        have := hK hx (iterado_positivo hx h) hz (salida_bits hb h) hd
          (by unfold k; omega) hr hq ha (desfase x k h)
        unfold k at this
        omega
      exact longitud_total hc (fun t ht _ => .inr (reunion he t ht))
    omega
  have := Nat.mul_le_mul_left K (show h+1≤b+h by omega)
  rw [add_mul]
  unfold k at hv
  omega

theorem escalas_locales (hs : ConcentracionPesos) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n k h b x L : ℕ} {I : Finset ℕ}, 0<x → x<2^b → 2*k≤n →
      0<L → Cubre (Malo x h) n L I →
      a*(k/(b+h+L)).log2 ≤ I.card+E := by
  obtain ⟨E,hE⟩ := escalas (reducir hs) a ha
  refine ⟨E+a*a,?_⟩
  intro n k h b x L I hx hb hk hL hc
  by_cases he : iterar k x=iterar k (iterar h x)
  · have hw : ∀ v<k/L, k+v*L<n ∧ Malo x h (k+v*L) := by
      intro v hv
      have ht := (Nat.mul_le_mul_right L (show v+1≤k/L from hv)).trans (Nat.div_mul_le_self k L)
      rw [Nat.succ_mul] at ht
      exact ⟨by omega,.inr (reunion he _ (by omega))⟩
    have hv : k/L≤I.card := by
      rw [←card_range (k/L)]
      apply card_le_card_of_surjOn (fun u => (u+L-1-k)/L)
      intro v h
      obtain ⟨ht,hh⟩ := hw v (mem_range.mp h)
      obtain ⟨u,hu,h1,h2⟩ := hc _ ht hh
      refine ⟨u,hu,le_antisymm ?_ ?_⟩
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hL,Nat.succ_mul]
        omega
      · rw [Nat.le_div_iff_mul_le hL]; omega
    have ht : k/(b+h+L)≤k/L := Nat.div_le_div_left (by omega) hL
    have := log_entero a (k/(b+h+L))
    omega
  have hd : Cubre (Distinta x (iterar h x)) k L I :=
    fun t ht hh => hc t (by omega) (.inl hh)
  have hz := hb.trans_le (Nat.pow_le_pow_right (by decide) (show b≤b+h by omega))
  have := hE hx (iterado_positivo hx h) hz (salida_bits hb h) he hL hd
  omega

#print axioms area_local
#print axioms escalas_locales
end Camaleonas.Intervalos
