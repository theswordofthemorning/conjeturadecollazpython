/- El umbral se aplica incluso si hay una mezcla de exponentes. -/
import PrecioAlturas
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset Real
variable {d e : ℕ} {η : ℝ}

def cortas (S : Finset Parte) (d e : ℕ) : Finset Parte :=
  S.filter (fun p => ¬(p.h<p.l ∧ e*p.h≤d*p.l))

theorem dilema (hf : PrecioFijo) (M : ℝ) (hη : 0<η) (hu : η≤1)
    (hd : 0<d) (he : 2*3^d≤2^e) :
    ∃ K A : ℕ, 0<K ∧ ∀ {x n b : ℕ} {S : Finset Parte}, 0<x → x<2^b →
      Lectura x n S → Abierta x S → (S.card:ℝ)≤M*masa b n → (A:ℝ)≤masa b n →
      (log 2/log 3-η)*masa b n ≤ (∑ p ∈ cortas S d e, masa (b+p.a) p.l)+
        ↑((K+2)*(2*d):ℕ)*suma b n (alta x b (2*d*(K+1))) := by
  obtain ⟨K,A,hK,hp⟩ := proporcion hf M hη hu
  refine ⟨K,A,hK,?_⟩
  intro x n b S hx hb hl ha hs ht
  have hv : 0<b := by by_contra! hh; simp [show b=0 by omega] at hb; omega
  refine (hp hx hb hl ha hs ht).trans ?_
  unfold cortas suma
  rw [sum_filter,descomponer hl,mul_sum,←sum_add_distrib]
  have hn (p : Parte) : 0≤↑((K+2)*(2*d):ℕ)*
      ∑ t ∈ Ico p.a (p.a+p.l), alta x b (2*d*(K+1)) t/((b:ℝ)+t) := by
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intros; unfold alta; split <;> positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show grandes S b K⊆S from filter_subset _ _) ?_)
  · apply sum_le_sum
    intro p h
    obtain ⟨hs',hg⟩ := mem_filter.mp h
    split
    · exact le_add_of_nonneg_right (hn p)
    · rename_i hh
      have hr := not_not.mp hh
      rw [zero_add]
      exact precio_altura (hl.palabras p hs') (ha p hs') hb hv hd he ⟨hr.1,hr.2⟩ hg
  · intro p _ _
    exact add_nonneg (by split; exact masa_pos _ _; exact le_rfl) (hn p)

#check dilema
#print axioms dilema
end Camaleonas.Repeticiones
