import CodexBPuentesV

/- Codex B · Si un suceso aumenta la cantidad de pares de un color
   al doblar un intervalo, otro debe compensarlo en la suma armónica. -/
namespace CodexBBalanceDoble
open Finset CodexBPuentesV Auditoria
open scoped Classical
noncomputable section
variable {p a b : ℕ → ℝ} {P Q : ℕ → Prop} {u v : ℕ}

def suma (p : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, p n/((n:ℝ)+1)
def Leve (p : ℕ → ℝ) := Summable (fun n=>p n/((n:ℝ)+1))
def punto (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0
def Raro (P : ℕ → Prop) := Summable (coste P)

theorem dos (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range (2*N), g n = ∑ n ∈ range N, (g (2*n)+g (2*n+1)) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

theorem cola (m : ∀ n, p n≤1) (N : ℕ) : suma p (2*N) ≤ suma p N + 1 := by
  unfold suma
  rw [two_mul,sum_range_add]
  apply add_le_add_right
  calc
    _ ≤ ∑ _n ∈ range N, 1/((N:ℝ)+1) := by
      apply sum_le_sum
      intro i _
      exact (div_le_div_of_nonneg_right (m _) (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast;linarith))
    _ ≤ 1 := by
      rw [sum_const,card_range,nsmul_eq_mul,←mul_div_assoc,mul_one,
        div_le_iff₀ (by positivity)]
      linarith

theorem paso (l : ∀ n, 0≤p n) (N : ℕ) :
    suma (fun n=>p (2*n)+p (2*n+1)) N ≤ 2*suma p (2*N) := by
  unfold suma
  rw [dos,Finset.mul_sum]
  apply sum_le_sum
  intro n _
  rw [add_div,mul_add]
  apply add_le_add
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [l (2*n)]
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    exact le_of_eq (by ring)

theorem balance (l : ∀ n, 0≤p n) (m : ∀ n, p n≤1)
    (c : ∀ n, a n+2*p n ≤ b n+p (2*n)+p (2*n+1)) (N : ℕ) :
    suma a N ≤ suma b N+2 := by
  have h : suma a N+2*suma p N ≤ suma b N+suma (fun n=>p (2*n)+p (2*n+1)) N := by
    unfold suma
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [←mul_div_assoc,← add_div,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [c i]) (by positivity)
  linarith only [h,paso l N,cola m N]

theorem compensa (l : ∀ n, 0≤p n) (m : ∀ n, p n≤1)
    (c : ∀ n, a n+2*p n ≤ b n+p (2*n)+p (2*n+1))
    (u : ∀ n, 0≤a n) (v : ∀ n, 0≤b n) (s : Leve b) : Leve a := by
  have t : ∀ n, 0≤a n/((n:ℝ)+1) := fun n=>div_nonneg (u n) (by positivity)
  have x : ∀ n, 0≤b n/((n:ℝ)+1) := fun n=>div_nonneg (v n) (by positivity)
  apply summable_of_sum_le (c:=(∑' n, b n/((n:ℝ)+1))+2) t
  intro w
  have e := balance l m c (w.sup id+1)
  refine le_trans (b:=suma a (w.sup id+1)) ?_ (e.trans ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun n y=>mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) y))
    · exact fun n _ _=>t n
  · unfold Leve at s
    exact add_le_add_left (s.sum_le_tsum _ (fun n _=>x n)) _

theorem valor (P : ℕ → Prop) (n : ℕ) : 0≤punto P n := by unfold punto;split <;> norm_num

theorem forma : Raro P ↔ Leve (punto P) := by
  have h : coste P = (fun n=>punto P n/((n:ℝ)+1)) := by
    funext n
    simp [coste,punto,ite_div]
  rw [Raro,Leve,h]

theorem equivalencia : Raro P ↔ Casi (punto P) (fun _=>0) := by
  rw [forma,Leve,Casi]
  simp only [sub_zero,abs_of_nonneg (valor P _)]

theorem Raro.restringe (s : Raro P) (h : 0<u) (v : ℕ) :
    Raro (fun n=>P (u*n+v)) := by
  rw [equivalencia]
  exact ((equivalencia.mp s).restricta h v)

theorem Raro.menor (s : Raro P) (h : ∀ n, Q n → P n) : Raro Q := by
  rw [forma]
  apply Summable.of_nonneg_of_le (fun n=>div_nonneg (valor Q n) (by positivity)) _ (forma.mp s)
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold punto
  split
  · next e => simp [h n e]
  · split <;> norm_num

theorem Raro.union (s : Raro P) (t : Raro Q) : Raro (fun n=>P n ∨ Q n) := by
  rw [forma]
  apply Summable.of_nonneg_of_le (fun n=>div_nonneg (valor _ n) (by positivity)) _
    (Summable.add (forma.mp s) (forma.mp t))
  intro n
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases p : P n <;> by_cases q : Q n <;> simp [punto,p,q]

theorem Raro.doble (s : Raro P) : Leve (fun n=>2*punto P n) := by
  simpa only [Leve,mul_div_assoc] using Summable.mul_left (2:ℝ) (forma.mp s)

end
end CodexBBalanceDoble
#print axioms CodexBBalanceDoble.balance
#print axioms CodexBBalanceDoble.compensa
#print axioms CodexBBalanceDoble.Raro.restringe
