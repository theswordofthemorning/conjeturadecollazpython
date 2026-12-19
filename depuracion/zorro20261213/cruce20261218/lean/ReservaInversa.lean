import RaizSimple

/-!
  La reserva de altura se parametriza. Para una primera entrada hay
  que proteger todos los impares. Para un mínimo bastará r=0.
-/
namespace Ratón.Tronco
open CollatzLocal CollatzLocal.Narrow NewTree Finset FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section

variable {u x y j k e a d r H K D : ℕ} {v : ℕ → ℕ} {A A' m w q : ℝ}
set_option maxRecDepth 8192
set_option exponentiation.threshold 30000
variable {F : Finset ℕ} {R C X : ℕ}
variable {T L n i b : ℕ}
open CollatzPosDens Gate Passage Ceiling Five
variable {t N B z U M : ℕ} {S : Finset ℕ}

structure Salida (b B R u : ℕ) : Prop where
  digito : u%3=2
  simple : ¬TPeriodic u
  paso : ∃ d, Trace b u 1 d
  piso : 3^R*(B+1) < 2^R*(oddPart u+1)
  alto : 2^R*u ≤ 8192*(3^R*B)

theorem elegir (hb : Odd b) (hu : ¬3 ∣ b) (hl : b≤B) (R : ℕ) :
    ∃ u, Salida b B R u := by
  obtain ⟨x,e,ho,hn,hmin,hmax,ht⟩ := lift_shift hb hu hl R
  have aux : ∃ y, Odd y ∧ ¬3 ∣ y ∧ ¬TPeriodic y ∧ x≤y ∧ y≤128*x ∧ ∃ k, Trace b y 1 k := by
    by_cases h : TPeriodic x
    · have hx := ho.pos
      exact ⟨64*x+21,Nat.odd_iff.mpr (by omega),by omega,alterna ho h,by omega,by omega,
        sustituta hb ho ht⟩
    exact ⟨x,ho,hn,h,le_rfl,by omega,e,ht⟩
  obtain ⟨y,hy,hy3,hp,hxy,hyx,k,tr⟩ := aux
  have hl' := hmin.trans_le (Nat.mul_le_mul_left (2^R) (Nat.succ_le_succ hxy))
  have hh := Nat.mul_le_mul_left (2^R) hyx
  rw [Nat.mul_left_comm] at hh
  by_cases hz : y%3=2
  · refine ⟨y,hz,hp,⟨k,tr⟩,?_,by omega⟩
    rwa [oddPart_of_odd hy]
  refine ⟨2*y,by omega,aislado (e:=1) hp (tmap_two_mul y),⟨k+1,tr.doubles 1⟩,?_,?_⟩
  · rwa [oddPart_two_mul hy.pos.ne',oddPart_of_odd hy]
  rw [Nat.mul_left_comm (2^R) 2]
  omega

theorem Salida.techo (h : Salida b B R u) (hp : 3^R ≤ 2^(R+K)) :
    u ≤ 2^(K+13)*B := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos R)
  calc
    _ ≤ 8192*(3^R*B) := h.alto
    _ ≤ 8192*(2^(R+K)*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
    _ = _ := by rw [pow_add,pow_add];ring

theorem Salida.guardia (h : Salida b B R u) (hr : r≤R) (ht : Trace u t r e) {i : ℕ}
    (hi : i≤r) : B < collatzAccel^[i] (oddPart t) := by
  have he : 3^r*(B+1) < 2^r*(oddPart u+1) := by
    have hu := h.piso
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc] at hu
    exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (by decide : 2≤3) d)).trans_lt hu)
  exact guard_shift (impar_parte ht.pos).1 ht.oddPart_accel he hi

set_option exponentiation.threshold 1000000 in
theorem alto_max : 3^429591 ≤ (2:ℕ)^(429591+251295) := by decide +kernel

#print axioms elegir
#print axioms Salida.techo
#print axioms Salida.guardia
#print axioms alto_max
end
end Ratón.Tronco
