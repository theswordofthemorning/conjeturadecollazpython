import ParejaFisica

/-!
  Transferencia de una serie sobre palabras a una serie armónica sobre
  enteros. Se lee la parte entera de log₂(x)/m, con cualquier entero m>0.
  Se cobra m veces la suma sobre las palabras, incluido el plazo cero.
-/
namespace TresPistas
open Fuse Fuse.Linear Finset Auditoria
open scoped Classical

def plazo (m x : ℕ) := Nat.log 2 x / m

theorem periodo (k x n : ℕ) (p : Pt) :
    walk k (2^k*n+x) p=walk k x p := by
  induction k generalizing x p with
  | zero => rfl
  | succ k ih =>
    rw [walk,walk,pow_succ',mul_assoc,Nat.mul_add_mod,Nat.mul_add_div (by decide)]
    exact ih _ _

theorem mismo_resto (k x : ℕ) (p : Pt) : walk k (x%2^k) p=walk k x p := by
  have h := periodo k (x%2^k) (x/2^k) p
  rw [add_comm,Nat.mod_add_div] at h
  exact h.symm

theorem acumular (g : ℕ → ℝ) (m n : ℕ)
    (h : ∀ i j, g (m*i+j)=g j) :
    (∑ x ∈ range (m*n),g x) = n*(∑ x ∈ range m,g x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_congr (s₁:=range m) rfl (fun i _ => h n i)]
    push_cast
    ring

theorem total_plazos (g : ℕ → ℝ) {m : ℕ} (hm : 0<m) (n : ℕ) :
    (∑ k ∈ range (m*n),g (k/m)) = m*(∑ j ∈ range n,g j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    have e : (∑ j ∈ range m, g ((m*n+j)/m))=m*g n := by
      rw [sum_congr rfl (fun j hj =>
        congrArg g (show (m*n+j)/m=n by rw [Nat.mul_add_div hm,
          Nat.div_eq_of_lt (mem_range.mp hj),add_zero]))]
      simp
    rw [e,mul_add]

variable {B : ℕ → ℕ → Prop} {g : ℕ → ℕ → ℝ}

noncomputable def media (g : ℕ → ℕ → ℝ) (k : ℕ) :=
  (∑ j ∈ range (2^k), g k j)/(2:ℝ)^k

theorem cobra_octava (per : ∀ k n j, g k (2^k*n+j)=g k j)
    (hg : ∀ k j, 0≤g k j) (hu : ∀ k j, B k j → 1≤g k j) (m h : ℕ) :
    (∑ x ∈ Ico (2^h) (2^(h+1)), costeQ (fun x => B (plazo m x) x) x) ≤ media g (h/m) := by
  let k := h/m
  have hk : k ≤ h := Nat.div_le_self h m
  let n := 2^(h-k)
  have ht : 2^k*n=2^h := by unfold n; rw [←pow_add,Nat.add_sub_of_le hk]
  have e (j : ℕ) : g k (2^h+j)=g k j := by rw [←ht,per]
  rw [sum_Ico_eq_sum_range,show 2^(h+1)-2^h=2^h by rw [pow_succ]; omega]
  calc
    _ ≤ ∑ j ∈ range (2^h), g k j/(2:ℝ)^h := by
      apply sum_le_sum
      intro j hj
      have hlog : plazo m (2^h+j)=k := by rw [plazo,Parejas.ventana (mem_range.mp hj)]
      by_cases hb : B k (2^h+j)
      · have h1 := hu _ _ hb
        rw [e] at h1
        simp only [costeQ,hlog,hb,ite_true]
        refine div_le_div₀ (hg k j) h1 (by positivity) ?_
        push_cast
        simp
      simp only [costeQ,hlog,hb,ite_false]
      exact div_nonneg (hg _ _) (by positivity)
    _ = media g (h/m) := by
      rw [←sum_div,←ht,acumular (g k) _ _ (per k)]
      have ee : (2:ℝ)^h=2^k*(n:ℝ) := by exact_mod_cast ht.symm
      rw [ee,media]
      have hn : (0:ℝ) < n := by unfold n; positivity
      dsimp only [k]
      field_simp

theorem transferencia (per : ∀ k n j, g k (2^k*n+j)=g k j)
    (hg : ∀ k j, 0≤g k j) (hu : ∀ k j, B k j → 1≤g k j)
    (hs : Summable (media g)) {m : ℕ} (hm : 0<m) :
    Summable (costeQ (fun x => B (plazo m x) x)) := by
  let P := fun x => B (plazo m x) x
  have e (n : ℕ) :
      (∑ x ∈ range (2^n), costeQ P x) ≤ ∑ j ∈ range n, media g (j/m) := by
    induction n with
    | zero => simp [costeQ]
    | succ n ih =>
      have ht : 2^n ≤ (2:ℕ)^(n+1) := by rw [pow_succ]; omega
      rw [←sum_range_add_sum_Ico _ ht,sum_range_succ]
      exact add_le_add ih (cobra_octava per hg hu m n)
  apply summable_of_sum_range_le (c:=(m:ℝ)*∑' i, media g i) (coste_positivo _)
  intro n
  have hn : n ≤ 2^(m*n) := (Nat.le_mul_of_pos_left _ hm).trans Nat.lt_two_pow_self.le
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun _ _ _ => coste_positivo _ _)).trans ((e (m*n)).trans ?_)
  rw [total_plazos _ hm]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun k _ =>
    div_nonneg (sum_nonneg fun j _ => hg k j) (by positivity))) (by positivity)

#print axioms periodo
#print axioms mismo_resto
#print axioms acumular
#print axioms total_plazos
#print axioms cobra_octava
#print axioms transferencia
end TresPistas
