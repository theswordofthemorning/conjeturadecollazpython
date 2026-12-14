/- Un borde adicional por intervalo sólo afecta a una masa pequeña
   cuando se mide con los denominadores b+h+t. -/
import BordesHuecos
namespace Camaleonas.Huecos
open Salidas Intervalos Finset
open scoped Classical
variable {z x n h : ℕ} {J : Cubierta} {η : ℝ}

noncomputable def valor (z : ℕ) (S : Finset ℕ) :=
  ∑ t ∈ S, 1/((z:ℝ)+t)

theorem pocos (hη : 0<η) :
    ∃ K : ℕ, ∀ {z : ℕ}, 0<z → ∀ S : Finset ℕ, valor z S ≤ (K:ℝ)+η*S.card := by
  obtain ⟨K,hK,hv⟩ := elegir hη 1
  refine ⟨K,?_⟩
  intro z hz S
  let F := fun t : ℕ => 1/((z:ℝ)+t)
  have ha : ∑ i ∈ S ∩ range K, F i ≤ (K:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ S ∩ range K, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        have ht : (1:ℝ)≤z := by exact_mod_cast hz
        exact div_le_self (by norm_num) (by linarith [show (0:ℝ)≤ i by positivity])
      _ ≤ _ := by
        simpa using (show ((S ∩ range K).card:ℝ)≤K by
          exact_mod_cast (card_le_card (inter_subset_right (s₁:=S) (s₂:=range K))).trans
            (card_range K).le)
  have hb : ∑ i ∈ S \ range K, F i ≤ η*S.card := by
    calc
      _ ≤ ∑ _ ∈ S \ range K, η := by
        apply sum_le_sum
        intro i hi
        have hu := Nat.le_of_not_lt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h))
        apply (div_le_iff₀ (by positivity : (0:ℝ)<z+i)).mpr
        exact hv.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show K≤z+i by omega)) hη.le)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        have ht : ((S \ range K).card:ℝ)≤S.card := by exact_mod_cast card_le_card sdiff_subset
        exact mul_le_mul_of_nonneg_left ht hη.le
  have he := add_le_add ha hb
  rw [sum_inter_add_sum_sdiff] at he
  exact he

theorem ensanchar (hη : 0<η) : ∃ K : ℕ, ∀ {z : ℕ}, 0<z →
    ∀ (J : Cubierta) (n h : ℕ), valor z (sitios J n h) ≤
      valor z (sitios J n 0)+(K+η*(h:ℝ)*J.card) := by
  obtain ⟨K,hK⟩ := pocos hη
  refine ⟨K,?_⟩
  intro z hz J n h
  let S := sitios J n h
  let T := sitios J n 0
  have hv : valor z (S ∩ T)≤valor z T :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)
  have he := add_le_add hv (hK hz (S \ T))
  unfold valor at *
  rw [sum_inter_add_sum_sdiff] at he
  refine he.trans ?_
  rw [mul_assoc η]
  have ht : ((S \ T).card:ℝ)≤(h:ℝ)*J.card := by exact_mod_cast extra J n h
  gcongr

theorem indicador (hh : 0<h) (J : Cubierta) (x i : ℕ) :
    carga x (etiqueta J h) i≤ if Toca J h i then 1+beta else 0 := by
  apply (carga_tope _ _ _).trans
  unfold etiqueta
  split <;> simp [hh.ne']

theorem longitud_carga (hh : 0<h) (J : Cubierta) (n x : ℕ) :
    (∑ i ∈ range n, carga x (etiqueta J h) i)≤(1+beta)*(sitios J n h).card := by
  refine (sum_le_sum (fun i _ => indicador hh J x i)).trans ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl

theorem masa_carga (hh : 0<h) (J : Cubierta) (z n x : ℕ) :
    suma z n (carga x (etiqueta J h)) ≤ (1+beta)*valor z (sitios J n h) := by
  unfold suma
  refine (sum_le_sum (fun i _ => div_le_div_of_nonneg_right
    (indicador hh J x i) (by positivity))).trans ?_
  simp only [ite_div,zero_div]
  rw [←sum_filter,valor,mul_sum]
  exact le_of_eq (sum_congr rfl (fun _ _ => by rw [mul_one_div]))

#print axioms pocos
#print axioms ensanchar
#print axioms longitud_carga
#print axioms masa_carga
end Camaleonas.Huecos
