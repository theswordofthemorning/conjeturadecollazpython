import Perdida

/-!
  El coste de exigir un bloque del mismo color se controla con la variación
  sublineal de Banthia. El radio es fijo y la etiqueta puede ser estable
  sólo por encima de una altura.
-/
namespace Franja
open Finset Filter Topology Auditoria Auditoria.Arbol
open CollatzLocal CollatzLocal.Narrow.TailDensity CollatzLocal.Descent
open scoped Classical
variable {F : ℕ → Prop} {M R i j : ℕ} {p : ℝ}

def Plana (F : ℕ → Prop) (R i : ℕ) := ∀ j : ℕ, i ≤ j+R → j ≤ i+R → F j

theorem coste_local (F : ℕ → Prop) (R i : ℕ) :
    luz F i - luz (Plana F R) (i+R) ≤ ∑ j ∈ range (2*R), edge F (i+j) := by
  have h (m : ℕ) : luz F i - luz F (i+m) ≤ ∑ j ∈ range m, edge F (i+j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,← add_assoc]
      have hm : luz F (i+m) - luz F (i+m+1) ≤ edge F (i+m) :=
        (le_abs_self _).trans_eq (abs_sub_comm _ _)
      linarith only [ih,hm]
  by_cases he : Plana F R (i+R)
  · have he' := he i (by omega) (by omega)
    simp only [luz,he,he',ite_true,sub_self]
    exact sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨x,hl,hu,hx⟩ := not_forall.mp he |>.imp fun _ a => not_imp.mp a |>.imp_right not_imp.mp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ x)
  have hg := (h m).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : m ≤ 2*R)) (fun _ _ _ => abs_nonneg _))
  simpa only [luz,hx,he,ite_false] using hg

theorem corre (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (n d : ℕ) :
    ∑ i ∈ range n, f (i+d) ≤ (∑ i ∈ range n, f i)+d := by
  have h : ∑ i ∈ range (n+d), f i ≤ (∑ i ∈ range n, f i)+d := by
    rw [sum_range_add]
    apply add_le_add_right
    exact (sum_le_sum (s:=range d) (fun i _ => (hf (n+i)).2)).trans_eq (by simp)
  rw [add_comm n d,sum_range_add] at h
  simp_rw [add_comm _ d]
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => (hf i).1)).trans h

theorem bloque (F : ℕ → Prop) (R n : ℕ) :
    |acum (luz F) n - acum (luz (Plana F R)) n| ≤
      (2*R:ℕ)*(changes F n+↑(2*R:ℕ))+R := by
  rw [abs_of_nonneg]
  · have h := sum_le_sum (s:=range n) (fun i _ => coste_local F R i)
    rw [sum_sub_distrib,sum_comm] at h
    have h1 : (∑ j ∈ range (2*R), ∑ i ∈ range n, edge F (i+j)) ≤
        (2*R:ℕ)*(changes F n+↑(2*R:ℕ)) := by
      calc
        _ ≤ ∑ _j ∈ range (2*R), (changes F n+↑(2*R:ℕ)) := by
          refine sum_le_sum fun j hj => ?_
          exact (corre (edge F) (fun i => ⟨abs_nonneg _,edge_small _ _⟩) n j).trans
            (add_le_add_right (Nat.cast_le.mpr (mem_range.mp hj).le) (changes F n))
        _ = _ := by simp; ring
    have h2 := corre (luz (Plana F R)) (lamp_mem _) n R
    unfold acum
    linarith only [h,h1,h2]
  · apply sub_nonneg.mpr
    apply sum_le_sum
    intro i _
    by_cases h : Plana F R i
    · simp [luz,h,h i (by omega) (by omega)]
    simp only [luz,h,ite_false]
    split <;> simp

theorem limite (hf : After M F) (hp : Ceiling.CommonDensity F p) (R : ℕ) :
    Tendsto (fun n : ℕ => acum (luz (Plana F R)) n / n) atTop (𝓝 p) := by
  have h1 : Tendsto (fun n : ℕ => acum (luz F) n / n) atTop (𝓝 p) := by
    refine (hp 1 0 (by decide)).congr' (Eventually.of_forall fun n => ?_)
    simp [acum,luz]
  have c (a : ℝ) : Sublinear (fun _ => a) := Sublinear.bounded (B:=|a|) fun _ => le_rfl
  have h2 : Sublinear (fun n => acum (luz F) n - acum (luz (Plana F R)) n) :=
    ((((variation hf).add (c ↑(2*R:ℕ))).const_mul ↑(2*R:ℕ)).add (c R)).of_le (bloque F R)
  simpa only [sub_div,sub_zero,sub_sub_cancel] using h1.sub h2.ratio

#print axioms coste_local
#print axioms corre
#print axioms bloque
#print axioms limite
end Franja
