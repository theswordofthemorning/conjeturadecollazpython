import Rapidos
import Aplicar

/-!
  Queda una obligación de reunión después de la criba de trayectorias.
  La equivalencia es por padre completo y por color. El resto armónico
  descartado se paga una sola vez por los dos lados y todos los colores.
-/
namespace Fibras
open Finset Auditoria CollatzLocal CollatzLocal.Slide
open CollatzPosDens.Level.FixedTime
open scoped Classical

variable {B G P : ℕ → Prop}

theorem serie_union (h : Summable (costeQ B)) (k : Summable (costeQ G)) :
    Summable (costeQ (fun i => B i ∨ G i)) := by
  refine Summable.of_nonneg_of_le (coste_positivo _) ?_ (h.add k)
  intro i
  by_cases a : B i <;> by_cases b : G i <;>
    simp [costeQ,a,b]

theorem lado {d : ℕ} (hd : d ≤ 2) :
    Summable (costeQ (fun q => lento (4*q-d))) := by
  have hi : Function.Injective (fun q : ℕ => 4*q-d) := fun a b e => by dsimp at e; omega
  refine Summable.of_nonneg_of_le (coste_positivo _) ?_ ((serie.comp_injective hi).mul_left 4)
  intro q
  simp only [Function.comp_apply]
  by_cases e : lento (4*q-d)
  · simp only [costeQ,e,ite_true]
    by_cases h : q=0
    · simp [h]
    have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hm : (0:ℝ)<(↑(4*q-d):ℝ) := by exact_mod_cast (show 0<4*q-d by omega)
    rw [←mul_div_assoc,div_le_div_iff₀ hq hm,one_mul,mul_one]
    exact_mod_cast Nat.sub_le (4*q) d
  · simp [costeQ,e]

def Ambos (q : ℕ) : Prop := Rapido (4*q-2) ∧ Rapido (4*q-1)

theorem descartar : Summable (costeQ (fun q => ¬Ambos q)) := by
  refine suma_subconjunto ?_ (serie_union (lado (d:=2) le_rfl) (lado (d:=1) (by decide)))
  intro q
  simp [lento,Ambos,imp_iff_not_or]

theorem recortar (h : Summable (costeQ (fun q => P q ∧ Ambos q))) :
    Summable (costeQ P) := by
  refine suma_subconjunto ?_ (serie_union h descartar)
  intro q hq
  by_cases ha : Ambos q
  · exact .inl ⟨hq,ha⟩
  · exact .inr ha

theorem padre {u a : ℕ} (ha : 1<a) :
    Retira u a ↔ Summable (costeQ (fun q => borde (Marca u a) q ∧ Ambos q)) := by
  rw [padre_serie u ha]
  exact ⟨suma_subconjunto (fun _ h => h.1),recortar⟩

theorem total :
    (∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x = 1) ↔
      Summable (costeQ (fun q => Separados q ∧ Ambos q)) := by
  constructor
  · intro h
    have vz : ∀ q, ¬Separados q := by
      rintro q ⟨hq,hn⟩
      exact hn (((vuelta _).mpr (h _ (by omega))).transita
        ((vuelta _).mpr (h _ (by omega))).simetria)
    unfold costeQ
    simp [vz]
  · intro h x hx
    exact (vuelta x).mp (Auditoria.global (fun _ e => e) (recortar h) x hx)

#print axioms serie_union
#print axioms lado
#print axioms descartar
#print axioms padre
#print axioms total
end Fibras
