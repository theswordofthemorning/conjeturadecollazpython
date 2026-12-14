/- Una sola cota superior para los períodos puede variar con la palabra. -/
import PesoPeriodos
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset Real
variable {M : ℝ}

theorem sin_grandes (hf : PrecioFijo) (M : ℝ) :
    ∃ K : ℕ, 0<K ∧ ∀ {x n b : ℕ} {S : Finset Parte}, 0<x → x<2^b →
      Lectura x n S → Abierta x S → grandes S b K=∅ → (S.card:ℝ)≤M*masa b n →
      masa b n≤4 := by
  obtain ⟨K,hK,hp⟩ := precio hf M (by norm_num : (0:ℝ)<1/12) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro x n b S hx hb hl ha hg hs
  have hh := hp hx hb hl ha hs
  rw [hg,sum_empty,mul_zero] at hh
  linarith

theorem exponente (hf : PrecioFijo) (hm : 0≤M) :
    ∃ K : ℕ, 0<K ∧ ∀ {x n b : ℕ} {S : Finset Parte}, 0<x → x<2^b →
      Lectura x n S → Abierta x S → (∀ p ∈ S, (K+2)*p.h≤p.l) →
      M*masa b n ≤ (S.card:ℝ)+4*M := by
  obtain ⟨K,hK,hp⟩ := sin_grandes hf M
  refine ⟨K,hK,?_⟩
  intro x n b S hx hb hl ha he
  have hv : (0:ℝ)≤S.card := by positivity
  by_cases hc : (S.card:ℝ)≤M*masa b n
  · have hg : grandes S b K=∅ := by
      apply eq_empty_of_forall_notMem
      intro p h
      obtain ⟨hs,hg⟩ := mem_filter.mp h
      have hu := he p hs
      rw [add_mul] at hu
      have := longitud (hl.palabras p hs) (ha p hs) hb
      omega
    have hw := hp hx hb hl ha hg hc
    nlinarith
  linarith

theorem tope (hf : PrecioFijo) (hm : 0≤M) :
    ∃ D : ℝ, 0≤D ∧ ∀ {x n b H : ℕ} {S : Finset Parte}, 0<x → x<2^b →
      Lectura x n S → Abierta x S → (∀ p ∈ S, p.h≤H) →
      M*masa (b+H) n ≤ (S.card:ℝ)+D := by
  obtain ⟨K,hK,hp⟩ := sin_grandes hf M
  refine ⟨M*(K+4),by positivity,?_⟩
  intro x n b H S hx hb hl ha he
  have hv : (0:ℝ)≤S.card := by positivity
  have hu : 0<b+H := by by_contra! hh; simp [show b=0 by omega] at hb; omega
  have hw := coste_inicial hu n (K*H)
  have hr : ((K*H:ℕ):ℝ)/((b+H:ℕ):ℝ)≤K := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) b]) (by positivity)
  have hw' := mul_le_mul_of_nonneg_left (hw.trans hr) hm
  by_cases hc : (S.card:ℝ)≤M*masa (b+H+K*H) n
  · have hg : grandes S (b+H+K*H) K=∅ := by
      apply eq_empty_of_forall_notMem
      intro p h
      obtain ⟨hs,hg⟩ := mem_filter.mp h
      have := Nat.mul_le_mul_left K (he p hs)
      omega
    have hh := hp hx (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hl ha hg hc
    nlinarith
  linarith

#check tope
#print axioms sin_grandes
#print axioms exponente
#print axioms tope
end Camaleonas.Repeticiones
