/- Dos cuantificadores distintos para las mismas ventanas de 34.
   La longitud ordinaria exige una cantidad fija de intervalos.
   La masa armónica permite una cantidad proporcional a la masa total. -/
import MasaHuecos
namespace Camaleonas.Huecos
open Salidas Intervalos Finset Real
variable {δ : ℝ}

theorem ordinaria (hs : PrecioFijo) (r : ℕ) (hd : 0<δ) :
    ∃ K : ℕ, ∀ {x b n : ℕ} {J : Cubierta}, 0<x → x<2^b → J.card≤r → Marcas x n J →
      (1-δ)*n ≤ (1+beta)*(sitios J n 0).card+b+K := by
  obtain ⟨C,hC⟩ := lineal hs (2*r) hd
  refine ⟨33*C+66*r,?_⟩
  intro x b n J hx hb hr hm
  have he := hC hx hb (by decide : 0<33) (admisible33 hx hm)
    ((fronteras _ _ _).trans (Nat.mul_le_mul_left _ hr))
  have hu := longitud_carga (by decide : 0<33) J n x
  have hp : (0:ℝ)≤1+beta := by linarith [beta_pos]
  have ha : ((sitios J n 33).card:ℝ)≤(sitios J n 0).card+33*(r:ℝ) := by
    exact_mod_cast ((area J n 33).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _))
  have hv := mul_le_mul_of_nonneg_left ha hp
  have hw := mul_le_mul_of_nonneg_right (show 1+beta≤2 by linarith [beta_uno])
    (show (0:ℝ)≤33*(r:ℝ) by positivity)
  push_cast at he ⊢
  linarith

theorem ponderada (hs : PrecioFijo) (M : ℝ) (hM : 0≤M) (hd : 0<δ) :
    ∃ K : ℕ, ∀ {x b n : ℕ} {J : Cubierta}, 0<x → x<2^b → Marcas x n J →
      (J.card:ℝ)≤M*masa (b+33) n →
      (1-δ)*masa (b+33) n ≤ (1+beta)*valor (b+33) (sitios J n 0)+K := by
  obtain ⟨C,hC⟩ := armonico hs (half_pos hd) (2*M)
  let η := δ/(132*(M+1))
  have ht : 0<η := by unfold η; positivity
  obtain ⟨D,hD⟩ := Camaleonas.Huecos.ensanchar ht
  refine ⟨C+2*D,?_⟩
  intro x b n J hx hb hm hr
  have hj : (cortes n (etiqueta J 33):ℝ)≤2*J.card := by exact_mod_cast fronteras J n 33
  have he := hC hx hb (by decide : 0<33) (admisible33 hx hm)
    (hj.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr (by norm_num)))
  have hu := masa_carga (by decide : 0<33) J (b+33) n x
  have hp : (0:ℝ)≤1+beta := by linarith [beta_pos]
  have ha := hD (by omega : 0<b+33) J n 33
  have hv := mul_le_mul_of_nonneg_left ha hp
  have hw := mul_le_mul_of_nonneg_right (show 1+beta≤2 by linarith [beta_uno])
    (show (0:ℝ)≤D+η*(33:ℝ)*J.card by positivity)
  have hi : 132*η*(M+1)=δ := by
    unfold η
    have := show 0<M+1 by linarith
    field_simp
  have hl := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤132*η by positivity)
  have hs' := mul_nonneg ht.le (masa_pos (b+33) n)
  have hn := congrArg (fun z => z*masa (b+33) n) hi
  push_cast at hv ⊢
  linarith

#check ordinaria
#check ponderada
#print axioms ordinaria
#print axioms ponderada
end Camaleonas.Huecos
