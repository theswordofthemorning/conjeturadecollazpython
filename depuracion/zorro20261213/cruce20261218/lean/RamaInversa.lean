import Level.Count.Tree.TreeNewGrowth
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
  Ratón y Leonas. Se reutiliza armRow de Banthia. Cada arista lleva
  además las dos fechas, el error afín y la paridad que distingue
  las dos ramas cuando coinciden los tiempos totales.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000

structure Rama (x y r e : ℕ) : Prop where
  camino : Trace x y r e
  paso : 0<e
  corto : e≤2
  paridad : tmap^[e-1] y % 2 = r
  abajo : 3^r*y ≤ 2^e*x
  arriba : 2^e*x ≤ 3^r*(y+r)

theorem eje (hx : 0<x) : Rama x (4*x) 0 2 := by
  refine ⟨(Trace.refl hx).doubles 2, by decide, le_rfl, ?_, by norm_num, by norm_num⟩
  rw [show 4*x = 2*(2*x) by omega, show 2-1=1 by decide, Function.iterate_one, tmap_two_mul]
  omega

theorem lateral (hx' : x≠2) (s : Second x y) {f : ℕ} (h : 3*y ≤ f*x) :
    ∃ e, Rama x y 1 e ∧ 2^e≤f := by
  obtain ⟨hy,z,b,hb,hz,he,rfl⟩ := s
  have hx : 0<x := by omega
  refine ⟨1+b, ⟨((Trace.refl hx).letter (by decide : 1≤1) hz he).doubles b,
    by omega, by omega, ?_, ?_, ?_⟩, ?_⟩
  · rw [show 1+b-1=b by omega,tmap_iterate_two_pow_mul,Nat.odd_iff.mp hz]
  · interval_cases b <;> norm_num <;> omega
  · interval_cases b <;> norm_num <;> omega
  · have hx0 : 2≤x := by have := hz.pos;omega
    have hx2 : 3≤x := by omega
    have hsmall : 2^b < x := by
      interval_cases b
      · exact hx0
      · simp only [pow_one] at hy ⊢
        by_contra! hle
        omega
    apply le_of_not_gt
    intro hf
    have hu := Nat.mul_le_mul_right x hf
    rw [Nat.succ_mul,pow_add] at hu
    have he' : 3*(2^b*z)+2^b = 2*2^b*x := by rw [← mul_left_comm,← mul_add_one,he]; ring
    rw [pow_one] at hu
    omega

def Factor (b r e : ℕ) := b^1250 * (2^e)^1127 ≤ 268435456^1250 * (3^r)^1127

theorem doble : Factor 76917044 0 2 := by unfold Factor; decide +kernel

theorem hijos (hv : RowTable v) (hx : x%3=2) :
    268435456 * raw v x ≤ 76917044 * raw v (4*x) ∨
    (268435456 * raw v x ≤ 220 * (76917044 * raw v (4*x)) ∧
      ∃ y e b, y%3=2 ∧ Rama x y 1 e ∧ Factor b 1 e ∧
        268435456 * raw v x ≤ 76917044 * raw v (4*x) + b * raw v y) := by
  by_cases hx2 : x=2
  · subst x
    obtain ⟨a,b,_⟩ := hv.rows 0
    refine .inr ⟨b,2,2,207107160,rfl,?_,by unfold Factor;decide +kernel,a⟩
    refine ⟨?_,by decide,le_rfl,by decide,by decide,by decide⟩
    exact ((Trace.refl (by decide : 0<2)).letter (by decide : 1≤1) (odd_one) rfl).doubles 1
  rcases hv.expand hx with h|⟨h,y,b,f,s,hf,_,_,hl,ht⟩
  · exact .inl h
  obtain ⟨e,p,hp⟩ := lateral hx2 s hf
  exact .inr ⟨h,y,e,b,s.1,p,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 1127)).trans hl,ht⟩

#print axioms eje
#print axioms lateral
#print axioms hijos
end
end Ratón.Tronco
