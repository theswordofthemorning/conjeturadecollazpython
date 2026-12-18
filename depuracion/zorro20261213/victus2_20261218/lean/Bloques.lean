import Criterio
/-!
Si los pendientes incluyen todas las separaciones verdaderas, basta sumar
sus densidades normalizadas por bloque. Los dos ejemplos de cota superior
se dejan como hipótesis. No se presupone que sean ciertos.
-/
namespace Auditoria
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {B : ℕ → Prop} {U : ℕ → ℕ}

def quedan (B : ℕ → Prop) (n : ℕ) :=
  #{q ∈ Ico (32^n) (32^(n+1)) | B q}
def tasa (U : ℕ → ℕ) (n : ℕ) : ℝ := (U n : ℝ) / 32^n

lemma coste_positivo (B : ℕ → Prop) (q : ℕ) : 0 ≤ costeQ B q := by
  unfold costeQ
  split <;> positivity

lemma por_bloque (B : ℕ → Prop) (n : ℕ) :
    ∑ q ∈ Ico (32^n) (32^(n+1)), costeQ B q ≤ tasa (quedan B) n := by
  unfold costeQ tasa quedan
  rw [← sum_filter]
  let S := (Ico (32^n) (32^(n+1))).filter B
  have h : ∀ q ∈ S, 1 / (q:ℝ) ≤ 1 / 32^n := by
    intro q hq
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).1
  exact (sum_le_sum h).trans_eq (by simp [S, div_eq_mul_inv])

lemma hasta_bloque (B : ℕ → Prop) (n : ℕ) :
    ∑ q ∈ range (32^n), costeQ B q ≤ ∑ k ∈ range n, tasa (quedan B) k := by
  induction n with
  | zero =>
    have hz : costeQ B 0 = 0 := by simp [costeQ]
    simp [hz]
  | succ n ih =>
    have h : (32:ℕ)^n ≤ 32^(n+1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
    rw [← sum_range_add_sum_Ico _ h, sum_range_succ]
    exact add_le_add ih (por_bloque B n)

theorem por_serie (h : Summable (tasa (quedan B))) : Summable (costeQ B) := by
  apply summable_of_sum_range_le (c := ∑' n, tasa (quedan B) n) (coste_positivo B)
  intro n
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt n (by decide : 1 < (32:ℕ))
  have sub := sum_le_sum_of_subset_of_nonneg (f := costeQ B)
    (range_mono hk.le) (fun _ _ _ => coste_positivo _ _)
  refine sub.trans ((hasta_bloque B k).trans ?_)
  exact h.sum_le_tsum _ fun _ _ => by unfold tasa; positivity

theorem por_bloques_212383 (pend : ∀ q, borde (Marca 589824 212383) q → B q)
    (ht : Summable (tasa (quedan B))) : Retira 589824 212383 :=
  descarta_212383 pend (por_serie ht)

theorem potencia31 {C : ℕ} (h : ∀ n, U (n+1) ≤ 31*U n + C*30^n)
    (n : ℕ) : U n + C*30^n ≤ (U 0+C)*31^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.mul_le_mul_left 31 ih
    rw [pow_succ,pow_succ]
    have he : (U 0+C)*(31^n*31) = 31*((U 0+C)*31^n) := by ring
    rw [he]
    rw [show C*(30^n*30) = 30*(C*30^n) by ring]
    have t := h n
    omega

theorem suma31 {C : ℕ} (h : ∀ n, U (n+1) ≤ 31*U n + C*30^n) :
    Summable (tasa U) := by
  have s := summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 31/32) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ => by unfold tasa; positivity) ?_
    (s.mul_left ((U 0:ℝ)+C))
  intro n
  unfold tasa
  rw [div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : U n ≤ (U 0+C)*31^n := (Nat.le_add_right _ _).trans (potencia31 h n)
  exact_mod_cast he

theorem telescopica {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ n, tasa U n ≤ K / (((n:ℝ)+1)*(n+2))) : Summable (tasa U) := by
  apply summable_of_sum_range_le (c := K) (fun _ => by unfold tasa; positivity)
  intro n
  let f : ℕ → ℝ := fun i => K/((i:ℝ)+1)
  have e (i : ℕ) : tasa U i ≤ f i - f (i+1) := by
    refine (h i).trans_eq ?_
    unfold f
    push_cast
    rw [show (i:ℝ)+1+1=i+2 by ring]
    field_simp
    ring
  refine (sum_le_sum (fun i _ => e i)).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ (by unfold f; positivity : 0 ≤ f n)).trans_eq (by simp [f])

theorem global31 {C : ℕ} (pend : ∀ q, Separados q → B q)
    (h : ∀ n, quedan B (n+1) ≤ 31*quedan B n + C*30^n) :
    ∀ x : ℕ, 0 < x → SeUnen collatz x 1 :=
  global pend (por_serie (suma31 h))

theorem padre31 {C : ℕ} (pend : ∀ q, borde (Marca 589824 212383) q → B q)
    (h : ∀ n, quedan B (n+1) ≤ 31*quedan B n + C*30^n) :
    Retira 589824 212383 :=
  por_bloques_212383 pend (suma31 h)

#print axioms por_serie
#print axioms por_bloques_212383
#print axioms telescopica
#print axioms global31
#print axioms padre31
end
end Auditoria
