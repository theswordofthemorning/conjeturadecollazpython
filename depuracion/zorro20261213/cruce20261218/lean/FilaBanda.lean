import Distancia
import Cruce

/-!
  Restricción certificada de la fila 19 de 24 de Victus 2.
  B se elige antes de sumar la serie. El término sin marca vale cero.
-/
namespace Parejas
open Salidas Auditoria Fibras CollatzLocal
open scoped Classical

variable {q : ℕ} {P : ℕ → Prop}

def extremos (B q : ℕ) :=
  let x := 4*q-2
  let k := Nat.log 2 x
  Ambos q ∧ B < diferencia k x ∧ distancia B k x

theorem traslado {F : ℕ → Prop} (hf : Summable (costeQ F)) :
    Summable (costeQ (fun q => F (4*q-2))) := by
  have hi : Function.Injective (fun q : ℕ => 4*q-2) := fun a b e => by dsimp at e; omega
  refine Summable.of_nonneg_of_le (coste_positivo _) ?_ ((hf.comp_injective hi).mul_left 4)
  intro q
  simp only [Function.comp_apply]
  by_cases e : F (4*q-2)
  · simp only [costeQ,e,ite_true]
    by_cases h : q=0
    · simp [h]
    have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hm : (0:ℝ)<(↑(4*q-2):ℝ) := by exact_mod_cast (show 0<4*q-2 by omega)
    rw [←mul_div_assoc,div_le_div_iff₀ hq hm,one_mul,mul_one]
    exact_mod_cast Nat.sub_le (4*q) 2
  · simp [costeQ,e]

theorem igual_impide (h : Separados q) (k : ℕ) :
    iterar k (4*q-2) ≠ iterar k (4*q-2+1) := by
  have := h.1
  rw [show 4*q-2+1=4*q-1 by omega]
  intro e
  exact h.2 (Raices.identicos.mp (QuinceMenos.encuentro e))

theorem marca_separa {u a : ℕ} (h : borde (Marca u a) q) : Separados q := by
  refine ⟨h.1,fun e => h.2 ?_⟩
  exact ⟨marca_estable _ _ _ _ e,marca_estable _ _ _ _ e.simetria⟩

theorem omitir (B : ℕ) :
    Summable (costeQ (fun q => Separados q ∧ ¬ extremos B q)) := by
  refine suma_subconjunto ?_ (serie_union descartar (traslado (banda B)))
  rintro q ⟨hs,he⟩
  by_cases ha : Ambos q
  · refine .inr ⟨igual_impide hs _, le_of_not_gt fun h => he ⟨ha,h,?_⟩⟩
    exact log_lejos (by have := hs.1; omega) h
  exact .inl ha

theorem recorte (B : ℕ) (hp : ∀ q, P q → Separados q) :
    Summable (costeQ P) ↔ Summable (costeQ (fun q => P q ∧ extremos B q)) := by
  refine ⟨suma_subconjunto (fun _ h => h.1),fun h => ?_⟩
  refine suma_subconjunto ?_ (serie_union h (omitir B))
  intro q hq
  by_cases ha : extremos B q
  · exact .inl ⟨hq,ha⟩
  exact .inr ⟨hp _ hq,ha⟩

theorem padre (B u : ℕ) {a : ℕ} (ha : 1<a) :
    Retira u a ↔ Summable (costeQ (fun q => borde (Marca u a) q ∧ extremos B q)) :=
  (padre_serie u ha).trans (recorte B (fun _ => marca_separa))

theorem total (B : ℕ) :
    (∀ x : ℕ, 0 < x → ∃ i : ℕ, collatz^[i] x = 1) ↔
      Summable (costeQ (fun q => Separados q ∧ extremos B q)) := by
  rw [←recorte B (fun _ (h : Separados _) => h), Fibras.total]
  exact ⟨Fibras.recortar,suma_subconjunto fun _ h => h.1⟩

#print axioms traslado
#print axioms igual_impide
#print axioms marca_separa
#print axioms omitir
#print axioms recorte
#print axioms padre
#print axioms total
end Parejas
