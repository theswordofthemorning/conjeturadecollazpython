import CodexBMediaComun

/- Codex B · Una condición con densidad común en toda progresión
   se separa de cualquier prueba periódica. -/
namespace CodexBMezclaPeriodica
open Finset Filter Topology CodexBPeriodicas CodexBDiscrepancia CodexBMediaComun
variable {A B : ℕ → Prop} {r u m : ℕ} {μ : ℝ}

def Ambos (A B : ℕ → Prop) (x : ℕ) := A x ∧ B x

theorem restringe (g : Comun B μ) (r : ℕ) (p : 0<u) : Comun (sobre B r u) μ := by
  intro a v h
  have e : sobre (sobre B r u) a v=sobre B (r+u*a) (u*v) := by
    funext x
    simp only [sobre,mul_add,mul_assoc,add_assoc]
  rw [e]
  exact g _ _ (Nat.mul_pos p h)

open Classical in
theorem cuenta_bloques (p : Periodica A m) (B : ℕ → Prop) (t : ℕ) :
    cuenta (Ambos A B) (m*t)=
      ∑ i∈(range m).filter A, cuenta (sobre B i m) t := by
  induction t with
  | zero => simp [cuenta]
  | succ t ih =>
    simp only [cuenta,card_filter] at ih ⊢
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ]
    rw [sum_add_distrib,add_right_inj,sum_filter]
    apply sum_congr rfl
    intro i _
    have e : m*t+i ≡ i [MOD m] := Nat.mul_add_mod _ _ _
    by_cases q : A i
    · have w : Ambos A B (m*t+i) ↔ sobre B i m t := by
        unfold Ambos sobre
        rw [p _ _ e,add_comm (m*t),and_iff_right q]
      rw [ite_eq_left q]
      exact if_congr w rfl rfl
    have w : ¬Ambos A B (m*t+i) := fun h=>q ((p _ _ e).mp h.1)
    rw [ite_eq_right q,ite_eq_right w]

theorem mezcla (p : Periodica A m) (l : 0<m) (g : Comun B μ) :
    Tendsto (media (Ambos A B)) atTop (𝓝 (μ*(cuenta A m:ℝ)/m)) := by
  classical
  have w := tendsto_finsetSum (f:=fun i n=>media (sobre B i m) n)
    (a:=fun _=>μ) ((range m).filter A) (fun i _=>g i m l)
  apply todo l
  have e : (fun n:ℕ=>media (Ambos A B) (m*n))=
      (fun n:ℕ=>(∑ i∈(range m).filter A, media (sobre B i m) n)/(m:ℝ)) := by
    funext n
    unfold media
    rw [cuenta_bloques p,Nat.cast_sum,Nat.cast_mul]
    simp only [div_eq_mul_inv,←sum_mul,mul_inv]
    ac_rfl
  rw [e]
  simpa [cuenta,mul_comm] using w.div_const (m:ℝ)

end CodexBMezclaPeriodica
#print axioms CodexBMezclaPeriodica.restringe
#print axioms CodexBMezclaPeriodica.cuenta_bloques
#print axioms CodexBMezclaPeriodica.mezcla
