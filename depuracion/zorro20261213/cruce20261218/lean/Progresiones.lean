import ReduccionFina

/-!
  El enunciado Fraction de la carpeta Thresholds pide r < u. Recuperamos
  todos los arranques no negativos de toda progresión fija de paso positivo.
-/
namespace Letras
open CollatzLocal CollatzLocal.Descent CollatzPosDens.Level.FixedTime
open Filter Topology Finset
open scoped Classical

theorem cualquiera {G : ℕ → Prop} {a : ℕ} (h : ∀ x, a ≤ x → ¬ G x) :
    ∃ p, Ceiling.CommonDensity (Visits G) p := by
  have hf : ∀ x : ℕ, a ≤ x → (Visits G (tmap x) ↔ Visits G x) := by
    intro x hx
    refine ⟨visit_short,fun he => ?_⟩
    have g := visit_next (h x hx) he
    by_cases e : x%2 = 0
    · rwa [show tmap x = collatz x by simp [tmap,collatz,e]]
    rw [← two_steps e]
    exact visit_next (h _ (by rw [collatz,ite_eq_right e]; omega)) g
  obtain ⟨p,_,hp⟩ := Narrow.cutoff_density hf
  exact ⟨p,hp⟩

theorem todos {n : ℕ} {v : ℝ} (h : Record.Fraction n v) :
    ∃ p : ℝ, v < p ∧ Ceiling.CommonDensity (Record.Enters n) p := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq⟩ := cualquiera (a:=2^n) (G:=fun y => 0 < y ∧ y < 2^n)
    (fun x e u => e.not_gt u.2)
  exact ⟨p,hp,by rw [show p = q from tendsto_nhds_unique (hf 1 0 (by decide)) (hq 1 0 (by decide))]
                 exact hq⟩

theorem todas547 : ∃ p : ℝ, 999021760 / 1000000000 < p ∧
    Ceiling.CommonDensity (Record.Enters 547) p :=
  todos Capas.Energia.visita547

#print axioms cualquiera
#print axioms todos
#print axioms todas547
end Letras
