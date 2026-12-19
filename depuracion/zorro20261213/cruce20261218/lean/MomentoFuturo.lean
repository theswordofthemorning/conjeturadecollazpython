import FondoDeClase

/-!
  La finitud del primer momento para una selección arbitraria de
  fondos equivale al soporte acotado. Basta incluso que el término
  general tienda a cero. Se especializa a cada componente.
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

def momento (F : ℕ → Prop) (b : ℕ) := (b:ℝ)*termino F b

theorem admite (datos : Datos) (hb : Bottom b) (hf : F b) :
    3 ≤ ((2^424738:ℕ):ℝ) * momento F b := by
  have h := cota datos hb
  rw [precio,Nat.cast_mul,mul_assoc] at h
  rw [momento,termino,ite_eq_left hf]
  exact h

theorem limite_soporte (datos : Datos) (ht : Tendsto (momento F) atTop (𝓝 0)) :
    ∃ B, ∀ b, Bottom b → F b → b≤B := by
  have hu := ht.const_mul ((2^424738:ℕ):ℝ)
  rw [mul_zero] at hu
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hu.eventually_lt_const (by norm_num : (0:ℝ)<3))
  exact ⟨B,fun b hb hf => le_of_not_gt fun he =>
    (hB b he.le).not_ge (admite datos hb hf)⟩

theorem soporte_suma (ht : ∃ B, ∀ b, Bottom b → F b → b≤B) :
    Summable (momento F) := by
  obtain ⟨B,hB⟩ := ht
  refine summable_of_ne_finset_zero (s:=range (B+1)) ?_
  intro b hb
  unfold momento termino
  split
  · have hh : ¬Bottom b := fun h => hb (mem_range.mpr
      (Nat.lt_succ_of_le (hB b h ‹F b›)))
    rw [ausente hh,mul_zero]
  rw [mul_zero]

theorem suma_iff (datos : Datos) :
    Summable (momento F) ↔ ∃ B, ∀ b, Bottom b → F b → b≤B :=
  ⟨fun h => limite_soporte datos h.tendsto_atTop_zero,soporte_suma⟩

theorem cero_iff (datos : Datos) :
    Tendsto (momento F) atTop (𝓝 0) ↔ Summable (momento F) :=
  ⟨fun h => soporte_suma (limite_soporte datos h),fun h => h.tendsto_atTop_zero⟩

theorem clase (datos : Datos) (hx : 0<x) :
    repite x ↔ Summable (momento (Identicos x)) := by
  rw [acotada hx,suma_iff datos]
  simp only [dentro,and_imp]

theorem clase_cero (datos : Datos) (hx : 0<x) :
    repite x ↔ Tendsto (momento (Identicos x)) atTop (𝓝 0) :=
  (clase datos hx).trans (cero_iff datos).symm

theorem todas_acotadas (datos : Datos) :
    FixedBound ↔ Summable (momento (fun _ => True)) := by
  rw [suma_iff datos]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,fun b hb _ => ?_⟩
    obtain ⟨i,hi⟩ := hB b hb.1.pos
    exact (posterior (suelo hb) i).trans hi.le
  rintro ⟨B,hB⟩
  refine ⟨B+1,fun x hx => ?_⟩
  obtain ⟨b,_,hb,i,hi⟩ := orbit_point hx
  exact ⟨i,hi.trans_lt (Nat.lt_succ_of_le (hB b hb trivial))⟩

#print axioms admite
#print axioms suma_iff
#print axioms cero_iff
#print axioms clase
#print axioms clase_cero
#print axioms todas_acotadas
end
end Futuro
