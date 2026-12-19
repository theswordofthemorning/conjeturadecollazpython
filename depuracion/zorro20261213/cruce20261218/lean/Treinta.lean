import SumaRitmo

/-!
  Para los enteros que incumplen el perfil completo hasta bajar de
  ℓ^30, la serie de sus recíprocos converge. ℓ es el rango binario.
-/
namespace Ritmo
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve
open scoped Classical
open Auditoria
noncomputable section
variable {h x : ℕ}

def margen (n : ℕ) := 2*limite (rango n) n
def error (x : ℕ) := margen (rango x)

def Bueno (x : ℕ) : Prop :=
  0<x ∧ Passage ((rango x)^30) x (error x)

def inicio (h : ℕ) : ℕ := 2^base h

theorem amplio (hx : inicio h ≤ x) :
    h ≤ rango (rango x) ∧ 2^(60*h) ≤ (rango x)^30 := by
  have hi : base h ≤ rango x := Nat.le_log_of_pow_le (by decide) hx
  have hh : 2^h ≤ base h := Nat.pow_le_pow_left (by decide) h
  refine ⟨Nat.le_log_of_pow_le (by decide) (hh.trans hi),?_⟩
  refine le_trans ?_ (Nat.pow_le_pow_left hi 30)
  rw [base,show 4=2^2 by decide,←pow_mul,←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by omega))

theorem convierte (hh : 1≤h) (hx : inicio h ≤ x) (hf : Limpio h x)
    (hg : Despejado (60*h) x) : Bueno x := by
  have hp : 0 < x := lt_of_lt_of_le (by unfold inicio; positivity) hx
  obtain ⟨hl,hu⟩ := amplio hx
  obtain ⟨t,ht,ha⟩ := llega hf hg (by omega) hp
  refine ⟨hp,t,ht.trans_le hu,fun i hi => (ha i hi).loosen ?_⟩
  exact mul_le_mul_of_nonneg_left (limite_mono hl le_rfl) (by norm_num)

def falla (x : ℕ) := ¬ Bueno x

theorem banda (hh : 1≤h) :
    ∑ x ∈ Ico (inicio h) (inicio (h+1)), costeQ falla x ≤ cuenta h := by
  let S := (Ico (inicio h) (inicio (h+1))).filter falla
  rw [show (∑ x ∈ Ico (inicio h) (inicio (h+1)), costeQ falla x) = harm S
    from by simp only [costeQ,←sum_filter,S,harm], harm_parts S (Limpio h),cuenta,add_comm]
  refine add_le_add (malos1 ?_) (malos2 hh ?_)
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact ⟨(mem_Ico.mp (mem_filter.mp ha).1).2,hb⟩
  intro x hx
  obtain ⟨ha,hf⟩ := mem_filter.mp hx
  obtain ⟨he,hq⟩ := mem_filter.mp ha
  obtain ⟨hl,hu⟩ := mem_Ico.mp he
  exact ⟨hu,hf,fun hg => hq (convierte hh hl hf hg)⟩

theorem bloques (n : ℕ) :
    ∑ x ∈ range (inicio (1+n)), costeQ falla x ≤
      (∑ x ∈ range (inicio 1), costeQ falla x) + ∑ i ∈ range n, cuenta (1+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : inicio (1+n) ≤ inicio (1+n+1) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [←Nat.add_assoc,←sum_range_add_sum_Ico _ hle,sum_range_succ,←add_assoc]
    exact add_le_add ih (banda (by omega))

theorem serie : Summable (costeQ falla) := by
  have hs : Summable (fun i : ℕ => cuenta (1+i)) :=
    suma.comp_injective (i:=fun i => 1+i) (fun _ _ h => Nat.add_left_cancel h)
  apply summable_of_sum_range_le (c :=
    (∑ x ∈ range (inicio 1), costeQ falla x) + ∑' i : ℕ, cuenta (1+i))
      (coste_positivo falla)
  intro n
  have hn : n ≤ inicio (1+n) := by
    refine (Nat.le_add_left _ 1).trans ?_
    refine (Nat.lt_two_pow_self).le.trans ?_
    exact (Nat.pow_le_pow_left (by decide : 2≤4) _).trans (Nat.lt_two_pow_self).le
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    (fun _ _ _ => coste_positivo _ _)).trans ((bloques n).trans ?_)
  exact add_le_add le_rfl (hs.sum_le_tsum _ (fun i _ => cuenta_pos _))

end
#print axioms amplio
#print axioms convierte
#print axioms banda
#print axioms bloques
#print axioms serie
end Ritmo
