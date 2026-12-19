import FilaTerna

/-!
  El árbol de Victus 2 detecta también cada sentido de cambio por separado.
  Se usa 1/(i+1) para el balance de los dos hijos. La cola hasta 2N cuesta
  como máximo una unidad.
-/
namespace Franja
open Finset Filter Topology Auditoria Auditoria.Arbol
open scoped Classical
noncomputable section
variable {G : ℕ → Prop} {p : ℝ}

def Pierde (G : ℕ → Prop) (i : ℕ) : Prop := G (i/2) ∧ ¬G i

def parte (G : ℕ → Prop) (i : ℕ) : ℝ := luz G i / (i+1:ℝ)
def antes (G : ℕ → Prop) (i : ℕ) : ℝ := luz G (i/2) / (i+1:ℝ)

theorem bajas (G : ℕ → Prop) (i : ℕ) :
    parte G i ≤ antes G (2*i) + antes G (2*i+1) := by
  unfold parte antes
  rw [show 2*i/2=i by omega,show (2*i+1)/2=i by omega]
  by_cases h : G i
  · simp only [luz,h,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    nlinarith
  simp [luz,h]

theorem tramo (G : ℕ → Prop) (n : ℕ) :
    ∑ i ∈ range (2*n), parte G i ≤ 1 + ∑ i ∈ range (2*n), antes G i := by
  have h1 : ∑ i ∈ range n, parte G i ≤ ∑ i ∈ range (2*n), antes G i := by
    rw [Fuse.Couple.split_bits,←sum_add_distrib]
    exact sum_le_sum fun _ _ => bajas G _
  have h2 : ∑ i ∈ range n, parte G (n+i) ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ range n, 1/(n+1:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        unfold parte luz
        split
        · exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        · simp
          positivity
      _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul,←mul_div_assoc,
          mul_one,div_le_iff₀ (by positivity : (0:ℝ)<n+1)]; linarith
  rw [show 2*n=n+n by omega,sum_range_add,add_comm,←Nat.two_mul]
  exact add_le_add h2 h1

theorem pago (G : ℕ → Prop) (i : ℕ) :
    coste (luz G) i + antes G i ≤ parte G i + 2*costeQ (Pierde G) i := by
  by_cases h : i=0
  · simp [h,coste,luz,parte,antes,costeQ]
  have ht : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero h
  by_cases ha : G i <;> by_cases hb : G (i/2) <;>
    simp [coste,luz,parte,antes,costeQ,Pierde,ha,hb]
  all_goals
    have := one_div_le_one_div_of_le ht (by linarith : (i:ℝ) ≤ i+1)
    simp only [one_div] at this
    linarith

theorem perdida (h1 : 0<p) (h2 : p<1)
    (h : Tendsto (fun n : ℕ => acum (luz G) n / n) atTop (𝓝 p)) :
    ¬ Summable (costeQ (Pierde G)) := by
  intro hs
  apply variacion_infinita (fun i => by unfold luz; split <;> simp) h1 h2 h
  apply summable_of_sum_range_le (c:=1+2*∑' i, costeQ (Pierde G) i)
    (fun i => by unfold coste; positivity)
  intro n
  have hg := sum_le_sum (s:=range (2*n)) (fun i _ => pago G i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at hg
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n≤2*n))
    (fun _ _ _ => by unfold coste; positivity)).trans ?_
  have hu := hs.sum_le_tsum (range (2*n)) (fun _ _ => coste_positivo _ _)
  linarith only [tramo G n,hg,hu]

end
#print axioms bajas
#print axioms tramo
#print axioms pago
#print axioms perdida
end Franja
