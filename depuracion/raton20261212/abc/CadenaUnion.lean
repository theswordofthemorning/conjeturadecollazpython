/- Los pares se acumulan sin imponer un número máximo de cambios. -/
import ParejasUnion
namespace Camaleonas.Uniones
open Salidas TresUnos PasoGiro CambiosFantasma Real OAI.NumberTheory.ABC
open PuenteFases (referencia)
variable {x n m a b G k : ℕ} {δ K A : ℝ}

theorem dos_copias (hABC : Conjecture) (he : 0<δ) :
    ∃ K : ℝ, 1≤K ∧ DosCopias δ K := by
  obtain ⟨K,hK,hh⟩ := negativas hABC he
  refine ⟨K,hK,?_⟩
  intro x n a m b hx ha hb
  have ht := hh x n a 0 m b hx ha hb
  rwa [Nat.zero_add,sin_hueco] at ht

theorem razon_uno (hu : δ<1) : 1≤razon δ :=
  le_add_of_nonneg_right (div_nonneg velocidad_pos.le (tarifa_pos hu).le)

theorem subir (hu : δ<1) {H : ℝ} (ht : tarifa δ*n≤H) :
    H+velocidad*n≤razon δ*H := by
  have hv := mul_le_mul_of_nonneg_left ht (div_nonneg velocidad_pos.le (tarifa_pos hu).le)
  rw [←mul_assoc,div_mul_cancel₀ _ (tarifa_pos hu).ne'] at hv
  unfold razon
  linarith

theorem agrupar (hu : δ<1) (ha : 0≤A) (hp : Tarifa G δ A) (hx : 0<x)
    (hc : Cadena G x n m) (hk : m≤2*k) :
    A+log ((x:ℝ)+1)+velocidad*n ≤ razon δ^k*(A+log ((x:ℝ)+1)) := by
  induction k generalizing x n m with
  | zero =>
    cases hc with
    | vacia => simp
    | unir => omega
  | succ k ih =>
    have hh : 0≤A+log ((x:ℝ)+1) := add_nonneg ha (log_nonneg (by simp))
    have hr := razon_uno hu
    have ht : 0≤razon δ := by linarith
    cases hc with
    | vacia =>
      simp only [Nat.cast_zero,mul_zero,add_zero]
      exact le_mul_of_one_le_left hh (one_le_pow₀ hr)
    | @unir _ n a j m hn hc =>
      cases hc with
      | vacia =>
        have hv : Copia G (iterar n x) 0 0 :=
          ⟨by simp [Sigue],by omega,by simp [referencia]⟩
        have hs := subir hu (hp hx hn hv)
        rw [pow_succ,mul_assoc]
        exact hs.trans (le_mul_of_one_le_left (mul_nonneg ht hh) (one_le_pow₀ hr))
      | @unir _ l b j' m' hl hc' =>
        have hs := subir hu (hp hx hn hl)
        rw [←sumar] at hc'
        have hi := ih (iterado_positivo hx (n+l)) hc' (by omega)
        have hg := crecer (n+l) x
        have h2 : A+log ((iterar (n+l) x:ℝ)+1) ≤ A+log ((x:ℝ)+1)+velocidad*↑(n+l:ℕ) := by
          linarith only [hg]
        have h3 := pow_nonneg ht k
        have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (one_le_pow₀ hr (n:=k)))
        have h5 := mul_le_mul_of_nonneg_left hs h3
        rw [←Nat.add_assoc,Nat.cast_add (n+l),pow_succ,mul_assoc]
        linarith only [hi,h4,h5]

theorem cadena (hABC : Conjecture) (he : 0<δ) (hu : δ<1) (G : ℕ) :
    ∃ A : ℝ, 0≤A ∧ ∀ x n m : ℕ, 0<x → Cadena G x n m →
      velocidad*n≤(razon δ^((m+1)/2)-1)*(A+log ((x:ℝ)+1)) := by
  obtain ⟨K,hK,hh⟩ := dos_copias hABC he
  obtain ⟨A,ha,hp⟩ := precio_par hK hh G
  refine ⟨A,ha,?_⟩
  intro x n m hx hc
  have hv := agrupar hu ha hp hx hc (show m≤2*((m+1)/2) by omega)
  linarith

#print axioms dos_copias
#print axioms agrupar
#print axioms cadena
end Camaleonas.Uniones
