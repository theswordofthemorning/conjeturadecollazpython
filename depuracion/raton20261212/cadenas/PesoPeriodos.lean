/- Con pocas piezas, gran parte de la masa recae en períodos que
   no son pequeños respecto de la posición donde empiezan. -/
import ExtremosPartes
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset Real
variable {M η : ℝ}

theorem precio (hf : PrecioFijo) (M : ℝ) {ε : ℝ} (he : 0<ε) (he' : ε≤1) :
    ∃ K : ℕ, 0<K ∧ ∀ {x n b : ℕ} {S : Finset Parte}, 0<x → x<2^b →
      Lectura x n S → Abierta x S → (S.card:ℝ)≤M*masa b n →
      (1-6*ε)*masa b n ≤ (1+beta)*(∑ p ∈ grandes S b K, masa (b+p.a) p.l)+2 := by
  obtain ⟨K,hK,hM,hk⟩ := escala hf M he he'
  refine ⟨K,hK,?_⟩
  intro x n b S hx hb hl ha hs
  have hp : 0<b := by by_contra! hh; simp [show b=0 by omega] at hb; omega
  have hz : (cortes n (codigo S b K):ℝ)≤2*S.card := by exact_mod_cast bordes S b K n
  have hi := hk hx hb (valido hl ha b K)
    (hz.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by norm_num)))
  have ht := extremos hl hp hK
  have hv : (S.card:ℝ)/K≤ε*masa b n := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<K),mul_right_comm]
    exact hs.trans (mul_le_mul_of_nonneg_right hM (masa_pos _ _))
  have hu := mul_le_mul_of_nonneg_left hv (show 0≤1+beta by linarith [beta_pos])
  have hw := mul_le_mul_of_nonneg_right (show 1+beta≤2 by linarith [beta_uno])
    (mul_nonneg he.le (masa_pos b n))
  linarith

theorem proporcion (hf : PrecioFijo) (M : ℝ) (hη : 0<η) (hu : η≤1) :
    ∃ K A : ℕ, 0<K ∧ ∀ {x n b : ℕ} {S : Finset Parte}, 0<x → x<2^b →
      Lectura x n S → Abierta x S → (S.card:ℝ)≤M*masa b n → (A:ℝ)≤masa b n →
      (log 2/log 3-η)*masa b n ≤ ∑ p ∈ grandes S b K, masa (b+p.a) p.l := by
  obtain ⟨K,hK,hp⟩ := precio hf M (by positivity : 0<η/12) (by linarith)
  obtain ⟨A,_,ha⟩ := elegir (half_pos hη) 2
  refine ⟨K,A,hK,?_⟩
  intro x n b S hx hb hl hc hs ht
  apply invertir hη.le (masa_pos _ _) (ha.trans (mul_le_mul_of_nonneg_left ht (half_pos hη).le))
  rw [show η/2=6*(η/12) by ring]
  exact hp hx hb hl hc hs

#check proporcion
#print axioms precio
#print axioms proporcion
end Camaleonas.Repeticiones
