import CodexBAvocetasElCosteEsElCuadradoDeUnCociente

/- Codex B · R2159 · Avocetas. Con un presupuesto B par, todos
los centros impares juntos cuestan a lo sumo B al cobrar el menor
de uno y el cuadrado del cociente B sobre el centro. -/
namespace CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares
open Finset
noncomputable section

def coste (b i : ℕ) : ℝ := min 1 ((2*(b:ℝ)/(2*i+1))^2)
def saldo (b i : ℕ) : ℝ :=
  if i<b then 2*(b:ℝ)-i else (b:ℝ)^2/i

variable {i b : ℕ}

theorem inicial (l : i≤b) (p : 0<b) : saldo b i=2*(b:ℝ)-i := by
  unfold saldo
  split
  · rfl
  have := (show i=b by omega)
  subst i
  field_simp
  ring

theorem paso (p : 0<b) (i : ℕ) :
    coste b i+saldo b (i+1)≤saldo b i := by
  rcases lt_or_ge i b with h|h
  · rw [inicial h.le p,inicial h p]
    unfold coste
    push_cast
    linarith only [min_le_left (1:ℝ) ((2*b/(2*i+1))^2)]
  have l : 0 < i := by omega
  rw [saldo,saldo,ite_eq_right (by omega : ¬i+1<b),ite_eq_right (by omega : ¬i<b)]
  unfold coste
  apply le_trans (add_le_add_left (min_le_right ..) _)
  push_cast
  field_simp
  nlinarith [sq_nonneg (b:ℝ)]

theorem total (p : 0<b) (n : ℕ) :
    (∑i ∈ range n,coste b i)≤2*(b:ℝ) := by
  have s : 0≤saldo b n := by
    unfold saldo
    split
    · have : (n:ℝ)≤b := by exact_mod_cast (show n≤b by omega)
      linarith
    positivity
  suffices (∑i ∈ range n,coste b i)+saldo b n≤2*(b:ℝ) by linarith
  clear s
  induction n with
  | zero => simp [saldo,p]
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    exact (add_le_add_right (paso p n) _).trans ih

theorem parcial (p : 0<b) (A : Finset ℕ) :
    (∑i ∈ A,coste b i)≤2*(b:ℝ) := by
  apply le_trans _ (total p (A.sup id+1))
  apply sum_le_sum_of_subset_of_nonneg
  · intro i h
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) h))
  intro i _ _
  exact le_min (by norm_num) (sq_nonneg _)

end
end CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares
#print axioms CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares.inicial
#print axioms CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares.paso
#print axioms CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares.total
#print axioms CodexBAvocetasLaSumaDeLosCostesDeTodosLosImpares.parcial
