import Palabras

/-! Del desacuerdo en la fila 19 al árbol binario. -/
namespace Auditoria.Flexibles
open Arbol Rutas Filter Topology CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {F : ℕ → Prop} {p : ℝ}

lemma eventual {M : ℕ} (e : ∀ n, M ≤ n → (F (tmap n) ↔ F n)) :
    Defecto (luz F) := by
  unfold Defecto Casi
  refine (summable_zero (α := ℝ) (β := ℕ)).congr_atTop ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  simp [luz, e n hn]

lemma fila (hf : Defecto (luz F)) (hs : Summable (costeQ (borde F))) :
    Fila (indices (luz F)) 24 19 := by
  have hi : Function.Injective (fun v : ℕ => 24*v+19) :=
    fun _ _ e => Nat.mul_left_cancel (by decide : 0 < 24) (Nat.add_right_cancel e)
  have a (v : ℕ) : 48*v+37 = 2*(24*v+19)-1 := by omega
  have b (v : ℕ) : 2*(48*v+37) = 4*(24*v+19)-2 := by omega
  have h := mitad hf 48 37 (by decide)
  simp only [b] at h
  have h' : Casi (fun v => indices (luz F) (24*v+19))
      (fun v => luz F (4*(24*v+19)-2)) := by
    simpa only [indices,a] using h
  refine h'.cadena ?_
  unfold Casi
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((hs.comp_injective hi).mul_left (24:ℝ))
  intro v
  simp only [Function.comp_apply]
  set q := 24*v+19
  have hq : 0 < q := by omega
  have hmod : q%24=19 := by omega
  have e : indices (luz F) (2*q) = luz F (4*q-1) := by
    unfold indices
    rw [show 2*(2*q)-1=4*q-1 by omega]
  rw [e]
  have u : 1 / ((v:ℝ)+1) ≤ 24 * (1 / (q:ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul,mul_one]
    exact_mod_cast (show q ≤ 24*(v+1) by omega)
  by_cases j : F (4*q-2) <;> by_cases k : F (4*q-1) <;>
    simp [luz,costeQ,borde,hmod,j,k] <;> simpa using u

theorem diverge (hf : Defecto (luz F)) (hp : 0 < p) (hq : p < 1)
    (h : Tendsto (fun n : ℕ => acum (fun i => indices (luz F) (i+1)) n / n)
      atTop (𝓝 p)) : ¬ Summable (costeQ (borde F)) := by
  intro hs
  have bin (i : ℕ) : indices (luz F) (i+1) = 0 ∨ indices (luz F) (i+1) = 1 := by
    unfold indices luz
    split <;> simp
  exact variacion_infinita bin hp hq h (transporte_flexible (ley hf) (fila hf hs))

#print axioms diverge
end
end Auditoria.Flexibles
