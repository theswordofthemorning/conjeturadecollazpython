/- Una cota que puede aplicarse a una lista de intervalos de anchuras
   dispares sin construir la unión ni pagar el máximo en cada sitio. -/
import RelojHuecos
namespace Camaleonas.Huecos
open Intervalos Finset Real

theorem union_cubierta {z : ℕ} (hz : 0<z) (n : ℕ) (J : Cubierta) :
    valor (z+1) (sitios J n 0)≤∑ u ∈ J, tramo z u := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h : sitios ∅ n 0=∅ := by ext; simp [sitios,Toca]
    simp [h,valor]
  | @insert u J hu ih =>
    let S := Ico u.1 (u.1+u.2)
    let T := sitios J n 0
    have ht : sitios (insert u J) n 0 ⊆ S ∪ T := by
      intro i hi
      obtain ⟨hn,v,hv,h1,h2⟩ := mem_filter.mp hi
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_union.mpr (.inl (mem_Ico.mpr ⟨h1,h2⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hn,v,hv,h1,h2⟩))
    have hv : valor (z+1) (S ∪ T)+valor (z+1) (S ∩ T)=valor (z+1) S+valor (z+1) T :=
      sum_union_inter
    have hp : 0≤valor (z+1) (S ∩ T) := by unfold valor; apply sum_nonneg; intros; positivity
    have hm : valor (z+1) (sitios (insert u J) n 0)≤valor (z+1) (S ∪ T) :=
      sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)
    rw [sum_insert hu]
    exact hm.trans ((le_trans (le_add_of_nonneg_right hp) hv.le).trans
      (add_le_add (intervalo hz u) ih))

theorem crecimiento (hs : PrecioFijo) {M η : ℝ} (hM : 0≤M) (he : 0<η)
    (ht : η≤log 2/log 3) :
    ∃ A : ℕ, ∀ {x b n : ℕ} {J : Cubierta}, 0<x → x<2^b → Marcas x n J →
      (J.card:ℝ)≤M*masa (b+33) n → (A:ℝ)≤masa (b+33) n →
      (log 2/log 3-η)*(log (((b+33:ℕ):ℝ)+n)-log (b+33:ℕ)) ≤
        ∑ u ∈ J, tramo (b+32) u := by
  obtain ⟨A,hA⟩ := fraccion_armonica hs M hM he
  refine ⟨A,?_⟩
  intro x b n J hx hb hm hr ha
  have hi := mul_le_mul_of_nonneg_left (entre_log (show 0<b+33 by omega) n).1
    (sub_nonneg.mpr ht)
  exact (hi.trans (hA hx hb hm hr ha)).trans (union_cubierta (by omega : 0<b+32) n J)

#check crecimiento
#print axioms union_cubierta
#print axioms crecimiento
end Camaleonas.Huecos
