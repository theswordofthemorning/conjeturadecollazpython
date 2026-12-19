import UnionInversa

/-!
  Antes del último impar de una traza se domina el destino físico,
  aunque sea par y su parte impar esté por debajo del umbral.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}
variable {θ : Prop} {l : BWord} {P : ℝ}
open Real
local notation "tr" => (2^1200:ℕ)
local notation "tope" => (414854:ℕ)
local notation "bits" => (17056:ℕ)
variable {f : Ficha} {I J : Finset Ficha}

def Protegido (B x r : ℕ) := ∀ i<r, B < collatzAccel^[i] (oddPart x)

theorem Protegido.une (h : Protegido B x r) (ht : Trace x y j k)
    (hy : Protegido B y j) : Protegido B y (r+j) := by
  intro i hi
  rcases lt_or_ge i j with hv|hv
  · exact hy i hv
  rw [←Nat.sub_add_cancel hv,Function.iterate_add_apply,ht.oddPart_accel]
  exact h _ (by omega)

private theorem iguales (hv : 0<x) (d : ℕ) : oddPart (2^d*x)=oddPart x := by
  have h := ((Trace.refl hv).doubles d).oddPart_accel
  exact h

theorem crudo (h : Trace u x r e) :
    u ≤ 2^r*x ∧ ∀ i<r, u ≤ 2^r*collatzAccel^[i] (oddPart x) := by
  induction h with
  | refl => exact ⟨by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @doubles y r e h d ih =>
    exact ⟨ih.1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))),
      by rw [iguales h.pos];exact ih.2⟩
  | @letter y r e d z h hd ho he ih =>
    have h2 := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (Nat.two_pow_pos 1) hd)
    norm_num at h2
    have hh : u≤2^(r+1)*z := by
      rw [pow_succ,Nat.mul_assoc]
      exact ih.1.trans (Nat.mul_le_mul_left _ (by have := ho.pos;omega))
    refine ⟨hh,?_⟩
    rw [oddPart_of_odd ho]
    intro i hi
    cases i with
    | zero => exact hh
    | succ i =>
      rw [Function.iterate_succ_apply,collatzAccel_eq_oddPart,he,iguales h.pos]
      exact (ih.2 i (by omega)).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cubierto (h : Trace u x r e) (hv : 2^r*B<u) : Protegido B x r := by
  intro i hi
  exact Nat.lt_of_mul_lt_mul_left (hv.trans_le ((crudo h).2 i hi))

theorem suficientes (h : Trace u x r e) : r≤e := by
  induction h <;> omega

#print axioms Protegido.une
#print axioms crudo
#print axioms cubierto

end
end Ratón.Tronco
