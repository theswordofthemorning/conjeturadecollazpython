import CodexBAvocetasDetector

/- Codex B · R663 · Avocetas. Los ocho restos resuelven la comparación para todo paso positivo. El bit de peso selecciona la pareja. -/
namespace CodexBAvocetasOchoRestos
open Salidas (iterar)
open Reinicios (alzar peso)
open CodexBAvocetasDetector (origen)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {z v i : ℕ}

theorem tabla : ∀ i<8,
    (iterar 4 (1+2*i)=iterar 3 (1+3*i) ↔ i=1) ∧
    (iterar 4 (1+2*i)≤ iterar 3 (1+3*i) →
      3^peso 4 (1+2*i)≤3^peso 3 (1+3*i)*3) ∧
    (iterar 3 (1+3*i)≤ iterar 4 (1+2*i) →
      3^peso 3 (1+3*i)*3≤3^peso 4 (1+2*i)) := by decide +kernel

theorem resto (h : i<8) (t : ℕ) :
    iterar 4 (1+2*(i+8*t))=iterar 3 (1+3*(i+8*t)) ↔ i=1 := by
  rw [show 1+2*(i+8*t)=1+2*i+2^4*t by ring,
      show 1+3*(i+8*t)=1+3*i+2^3*(3*t) by ring,
      (alzar ..).1,(alzar ..).1,←mul_assoc _ 3 t]
  obtain ⟨u,f,g⟩ := tabla i h
  rw [←u]
  rcases lt_trichotomy (iterar 4 (1+2*i)) (iterar 3 (1+3*i)) with l|l|l
  · exact iff_of_false (Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ (f l.le))).ne l.ne
  · simp only [l,le_antisymm (f l.le) (g l.ge)]
  exact iff_of_false (Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ (g l.le))).ne' l.ne'

theorem completo (a : 0<z) (b : 0<v) :
    iterar 4 (z+2*v)=iterar 3 (z+3*v) ↔ z=1 ∧ v%8=1 := by
  have u := resto (Nat.mod_lt v (by decide : 0<8)) (v/8)
  rw [Nat.mod_add_div] at u
  constructor
  · intro e
    have g := origen a b e
    exact ⟨g,u.mp (by rwa [←g])⟩
  rintro ⟨rfl,t⟩
  exact u.mpr t

theorem alterna (w : ℕ) : 3^w%8=1+2*(w%2) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    rcases Nat.mod_two_eq_zero_or_one w with u|u
    · rw [u,show (w+1)%2=1 by omega]
    rw [u,show (w+1)%2=0 by omega]

end CodexBAvocetasOchoRestos
#print axioms CodexBAvocetasOchoRestos.tabla
#print axioms CodexBAvocetasOchoRestos.resto
#print axioms CodexBAvocetasOchoRestos.completo
#print axioms CodexBAvocetasOchoRestos.alterna
