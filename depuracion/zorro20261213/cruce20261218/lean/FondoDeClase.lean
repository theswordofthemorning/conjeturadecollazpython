import SucesionFutura

/-!
  En una componente con ciclo hay un último fondo. En las demás,
  cada franja estricta sobre el primer fondo contiene otro de la
  misma componente. Se avanza en el valor del mínimo.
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

def dentro (x b : ℕ) := Bottom b ∧ Identicos x b

theorem propio (hb : Bottom b) : dentro b b :=
  ⟨hb,identicos_refl _⟩

theorem primero (hx : 0<x) : ∃ b, dentro x b ∧ b≤rim x := by
  obtain ⟨b,hb,hu,i,hi⟩ := orbit_point hx
  exact ⟨b,⟨hu,identicos.mpr ⟨i,0,hi⟩⟩,hb⟩

theorem dentro.avanza (h : dentro x b) : dentro x (siguiente b) :=
  ⟨luego h.1.1,identicos_trans h.2 (mismo_siguiente _)⟩

theorem arriba (h : dentro x b) (he : ¬repite x) :
    b<siguiente b ∧ siguiente b≤rim b := by
  obtain ⟨hl,hh⟩ := sobre h.1.1.pos (suelo h.1)
  exact ⟨lt_of_le_of_ne hl (fun e => he (alguna.mpr
    ⟨b,(fijo_periodico h.1).mp e.symm,h.2⟩)),hh⟩

theorem control (h : dentro x b) (hp : periodo b) (hy : Identicos x y) :
    minimo y≤b := by
  obtain ⟨i,hi⟩ := toca hp (identicos_trans (identicos_symm hy) h.2)
  exact (baja y i).trans_eq hi

theorem fin_ciclo (hx : 0<x) (h : repite x) :
    ∃ b, dentro x b ∧ periodo b ∧ ∀ y, Identicos x y → minimo y≤b := by
  obtain ⟨c,hc,he⟩ := alguna.mp h
  obtain ⟨b,_,hb,i,hi⟩ := orbit_point (inicio_positivo (identicos_symm he) hx)
  have hp : periodo b := by rw [←hi];exact eleva_periodo hc _
  have hh : dentro x b := ⟨hb,identicos_trans he (identicos.mpr ⟨i,0,hi⟩)⟩
  exact ⟨b,hh,hp,fun _ => control hh hp⟩

theorem crece (h : dentro x b) (he : ¬repite x) (i : ℕ) :
    dentro x (siguiente^[i] b) ∧ b+i ≤ siguiente^[i] b := by
  induction i with
  | zero => exact ⟨h,le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.avanza,lt_of_le_of_lt ih.2 (arriba ih.1 he).1⟩

theorem estrecha (h : dentro x b) (he : ¬repite x) (hb : b≤B) :
    ∃ c, dentro x c ∧ B<c ∧ c≤rim B := by
  have ht : ∃ i : ℕ, B<siguiente^[i] b :=
    ⟨B+1,lt_of_lt_of_le (by omega) (crece h he _).2⟩
  have hz : Nat.find ht ≠ 0 := by
    intro hz
    have hv := Nat.find_spec ht
    rw [hz,Function.iterate_zero_apply] at hv
    exact hv.not_ge hb
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hp : siguiente^[i] b≤B := le_of_not_gt (Nat.find_min ht (by omega))
  have hg := (arriba (crece h he i).1 he).2
  refine ⟨_,(crece h he (Nat.find ht)).1,Nat.find_spec ht,?_⟩
  rw [hi,Function.iterate_succ_apply']
  exact hg.trans (by unfold rim;omega)

theorem acotada (hx : 0<x) : repite x ↔ ∃ B, ∀ b, dentro x b → b≤B := by
  constructor
  · intro h
    obtain ⟨b,_,_,hb⟩ := fin_ciclo hx h
    exact ⟨b,fun a ha => (suelo ha.1).symm.le.trans (hb a ha.2)⟩
  rintro ⟨B,hB⟩
  by_contra he
  obtain ⟨b,hb,_⟩ := primero hx
  obtain ⟨c,hc,hh,_⟩ := estrecha hb he (hB b hb)
  exact hh.not_ge (hB c hc)

#print axioms arriba
#print axioms fin_ciclo
#print axioms crece
#print axioms estrecha
#print axioms acotada
end
end Futuro
