import ParticionRamas
import TablaPresion

/-!
  En el corte se cargan las hojas, pero se cuentan los nodos
  interiores. Así los saltos largos no agrandan el intervalo.
-/
namespace Rapidez
open Finset Ratón.Flexible
variable {a b c d e i j k r s t x y z n u v N L H K : ℕ}
local notation "U" => (10000000:ℕ)
local notation "W" => (1000000:ℕ)
local notation "A" => (24082246:ℕ)
local notation "B" => (17411012:ℕ)
noncomputable section
open CollatzPosDens CollatzLocal
open scoped Classical
variable {S : Finset ℕ} {V : ℕ → Prop}
open FourRoute CollatzPosDens.Level.FixedTime
variable {F : ℕ → Finset ℕ}

theorem legales : Pesos := pesos bloque

theorem reparte (h : Nodo a x r s c) (hf : familia a k x c F)
    (ha : ∀ e∈hijos x c, masa k (r+1) (s+e) (hijo x e) (saldo c e) ≤ 1+3*(#(F e):ℝ)) :
    masa k r s x c ≤ 1+3*(#(grupo x c F):ℝ) := by
  have hu : (#(hijos x c):ℝ)≤4 := by exact_mod_cast (legales x c h.unidad h.tope).2.2.1
  refine (crece legales h.unidad h.tope k r s).trans (le_trans (sum_le_sum ha) ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum,total h hf]
  push_cast
  linarith

theorem parte (h : Nodo a x r s c) (hn : 15*k≤n+r) :
    ∃ S : Finset ℕ, Lote a k x S ∧ masa k r s x c ≤ 1+3*(#S:ℝ) ∧
      (2^s < 2^(5*k)*3^r → x∈S) := by
  induction n using Nat.strong_induction_on generalizing x r s c with
  | h n ih =>
    rcases lt_or_ge (2^s) (2^(5*k)*3^r) with hi|hi
    · have ht := termina (by have := h.bits;omega) hi
      have avanzar (e : ℕ) (he : e∈hijos x c) :=
        ih (n-1) (by omega) (paso h he).1 (by omega)
      choose! F hF using avanzar
      have hf : familia a k x c F := fun e he => (hF e he).1
      exact ⟨grupo x c F,combina h hi hf,reparte h hf (fun e he => (hF e he).2.1),
        fun _ => mem_insert_self ..⟩
    refine ⟨∅,by simp [Lote],?_,fun he => (he.not_ge hi).elim⟩
    simpa using hoja legales h.unidad h.tope hi

theorem muchos (ha : 1<a) (ho : Odd a) (hu : ¬3 ∣ a) (hk : 0<k) :
    ∃ S : Finset ℕ, (∀ x∈S, Interior a k x) ∧ a∈S ∧ 2^(4*k)≤224*S.card := by
  obtain ⟨S,hS,hm,h⟩ := parte (k:=k) (n:=15*k) (iniciar ha ho hu) (by omega)
  have ha' := h (by rw [pow_zero,pow_zero,mul_one];exact one_lt_pow₀ (by decide) (by omega))
  have hs : (1:ℝ)≤S.card := by exact_mod_cast card_pos.mpr ⟨a,ha'⟩
  have hf := inicial legales hu k
  have hh : (2:ℝ)^(4*k)≤224*S.card := by linarith only [hs,hf,hm]
  exact ⟨S,fun x hx => (hS x hx).1,ha',by exact_mod_cast hh⟩

#print axioms legales
#print axioms reparte
#print axioms parte
#print axioms muchos
end
end Rapidez
