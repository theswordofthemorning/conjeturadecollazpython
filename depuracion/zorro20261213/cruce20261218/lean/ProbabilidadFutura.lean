import SumaFutura

/-!
  Ley en los naturales con estimación del error al preguntar por
  cualquier conjunto. No se supone que conozcamos qué pesos son cero.
-/
namespace Futuro
open Finset Filter Topology CollatzLocal CollatzPosDens
open Narrow Narrow.TailDensity Gate Passage Ceiling
open Raices IgualdadIdentitaria Ratón.Tronco
open scoped Classical
noncomputable section
variable {a b c d e i j k m n x y z B D H K M N T : ℕ}
variable {p q ε : ℝ} {F G : ℕ → Prop} {S U : Finset ℕ}
set_option exponentiation.threshold 1000000

def termino (F : ℕ → Prop) (b : ℕ) : ℝ := if F b then peso b else 0
def prob (F : ℕ → Prop) := ∑' b, termino F b

theorem acotado (F : ℕ → Prop) (b : ℕ) : 0 ≤ termino F b ∧ termino F b ≤ peso b := by
  unfold termino
  split
  · exact ⟨nn b,le_rfl⟩
  exact ⟨le_rfl,nn b⟩

theorem serie (F : ℕ → Prop) : HasSum (termino F) (prob F) :=
  (Summable.of_nonneg_of_le (fun b => (acotado F b).1) (fun b => (acotado F b).2)
    total.summable).hasSum

theorem complemento (F : ℕ → Prop) : prob F + prob (fun b => ¬F b)=1 := by
  apply HasSum.unique _ total
  convert (serie F).add (serie (fun b => ¬F b)) using 1
  ext b
  by_cases h : F b <;> simp [termino,h]

theorem lado (F : ℕ → Prop) (S : Finset ℕ) : (∑ b∈S.filter F,peso b) ≤ prob F := by
  rw [sum_filter]
  exact (serie F).summable.sum_le_tsum _ (fun b _ => (acotado F b).1)

theorem diferencia (F : ℕ → Prop) (S : Finset ℕ) :
    prob F - (∑ b∈S.filter F,peso b) ≤ 1 - (∑ b∈S,peso b) := by
  have he : ∑ b∈S,peso b = (∑ b∈S.filter F,peso b) +
        ∑ b∈S,termino (fun b => ¬F b) b := by
    rw [sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : F x <;> simp [termino,h]
  have hh := (serie (fun b => ¬F b)).summable.sum_le_tsum S
    (fun b _ => (acotado _ b).1)
  rw [he,←complemento F]
  unfold prob
  linarith only [hh]

theorem positiva (datos : Datos) : 0 < prob F ↔ ∃ b, Bottom b ∧ F b := by
  constructor
  · intro h
    by_contra! hg
    have he : termino F = fun _ => 0 := by
      ext b
      rw [termino]
      split
      · exact ausente (fun hb => hg _ hb ‹F b›)
      exact rfl
    rw [prob,he,tsum_zero] at h
    exact (lt_irrefl _ h)
  rintro ⟨b,hb,hg⟩
  have h := (serie F).summable.sum_le_tsum {b} (fun b _ => (acotado F b).1)
  rw [sum_singleton,show termino F b=peso b by simp [termino,hg]] at h
  exact ((soporte datos).mpr hb).trans_le h

theorem igual_prob (h : ∀ b, Bottom b → (F b ↔ G b)) : prob F=prob G := by
  unfold prob
  apply tsum_congr
  intro b
  by_cases hb : Bottom b
  · exact if_congr (h b hb) rfl rfl
  simp [termino,ausente hb]

#print axioms serie
#print axioms complemento
#print axioms diferencia
#print axioms positiva
#print axioms igual_prob
end
end Futuro
