/- Los dos límites inferiores en forma cuantificada, con el coeficiente
   escrito como cociente exacto de logaritmos. -/
import DensidadHuecos
namespace Camaleonas.Huecos
open Salidas Intervalos Real
variable {η : ℝ}

theorem invertir (hu : 0≤η) {X Y Z : ℝ} (hx : 0≤X)
    (hy : Z≤(η/2)*X) (h : (1-η/2)*X≤(1+beta)*Y+Z) :
    (log 2/log 3-η)*X≤Y := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1+beta by linarith [beta_pos])
  have hz := mul_nonneg beta_pos.le (mul_nonneg hu hx)
  rw [←mul_assoc,mul_sub,reciproco]
  linarith

theorem fraccion (hs : PrecioFijo) (r : ℕ) (he : 0<η) :
    ∃ A : ℕ, ∀ {x b n : ℕ} {J : Cubierta}, 0<x → x<2^b → J.card≤r → Marcas x n J →
      A*(b+1)≤n → (log 2/log 3-η)*n ≤ (sitios J n 0).card := by
  obtain ⟨K,hK⟩ := ordinaria hs r (half_pos he)
  obtain ⟨A,_,ha⟩ := elegir (half_pos he) (K+1)
  refine ⟨A,?_⟩
  intro x b n J hx hb hr hm hn
  have hj := hK hx hb hr hm
  rw [add_assoc] at hj
  apply invertir he.le (by positivity) _ hj
  have hv : (A:ℝ)*(b+1)≤n := by exact_mod_cast hn
  have hu := mul_le_mul_of_nonneg_right ha (show (0:ℝ)≤b+1 by positivity)
  have hi := mul_le_mul_of_nonneg_left hv (half_pos he).le
  nlinarith [show (0:ℝ)≤(K:ℝ)*b by positivity]

theorem fraccion_armonica (hs : PrecioFijo) (M : ℝ) (hM : 0≤M) (he : 0<η) :
    ∃ A : ℕ, ∀ {x b n : ℕ} {J : Cubierta}, 0<x → x<2^b → Marcas x n J →
      (J.card:ℝ)≤M*masa (b+33) n → (A:ℝ)≤masa (b+33) n →
      (log 2/log 3-η)*masa (b+33) n ≤ valor (b+33) (sitios J n 0) := by
  obtain ⟨K,hK⟩ := ponderada hs M hM (half_pos he)
  obtain ⟨A,_,ha⟩ := elegir (half_pos he) K
  refine ⟨A,?_⟩
  intro x b n J hx hb hm hr ht
  exact invertir he.le (masa_pos _ _) (ha.trans
    (mul_le_mul_of_nonneg_left ht (half_pos he).le)) (hK hx hb hm hr)

#check fraccion
#check fraccion_armonica
#print axioms fraccion
#print axioms fraccion_armonica
end Camaleonas.Huecos
