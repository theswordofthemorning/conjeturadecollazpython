import RutasNumerosas
import Level.FormA.Korobov

/-!
  Se usa el orden de 4 módulo una potencia de tres. La positividad en
  la clase del cinco se propaga a toda clase de dígito dos.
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

private theorem cero (i : ℕ) : (5*4^i)%3=2 := by
  rw [Nat.mul_mod,Nat.pow_mod,show 4%3=1 by decide,one_pow]
  rfl

theorem generador (n : ℕ) (hx : x%3=2) :
    ∃ i, 5*4^i ≡ x [MOD 3^(n+1)] := by
  have ho : orderOf (4 : ZMod (3^(n+1))) = 3^n := by
    have he := ZMod.orderOf_one_add_prime Nat.prime_three (by decide) n
    rwa [show (1 + ((3 : ℕ) : ZMod (3^(n+1)))) = 4 by norm_num] at he
  let g (i : ℕ) := 5*4^i%3^(n+1)/3
  have haux i := reduce (by omega : 0<n+1) (cero i)
  have hmap : Set.MapsTo g ↑(range (3^n)) ↑(range (3^n)) :=
    fun i _ => mem_range.mpr (haux i).2
  have hinj : Set.InjOn g ↑(range (3^n)) := by
    intro i hi j hj he
    have hm : 5*4^i ≡ 5*4^j [MOD 3^(n+1)] := by
      unfold Nat.ModEq
      rw [(haux i).1,(haux j).1]
      exact congrArg (fun z => 2+3*z) he
    have hc := Nat.ModEq.cancel_left_of_coprime
      ((show Nat.Coprime 3 5 by decide).pow_left (n+1)) hm
    have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
    push_cast at he'
    have inj := pow_injOn_Iio_orderOf (x:=(4 : ZMod (3^(n+1))))
    rw [ho] at inj
    exact inj (mem_range.mp hi) (mem_range.mp hj) he'
  have hs := surjOn_of_injOn_of_card_le g hmap hinj le_rfl
  have hu := reduce (by omega : 0<n+1) hx
  obtain ⟨i,_,he⟩ := hs (show x%3^(n+1)/3 ∈ range (3^n) from mem_range.mpr hu.2)
  refine ⟨i,?_⟩
  unfold Nat.ModEq
  rw [(haux i).1,hu.1]
  exact congrArg (fun z => 2+3*z) he

theorem propaga (h : RowTable v) (i : ℕ) : 0 < raw v (5*4^i) := by
  induction i with
  | zero => exact h.tip
  | succ i ih =>
    rw [pow_succ',show 5*(4*4^i)=4*(5*4^i) by ring]
    rcases hijos h (cero i) with he|⟨he,_⟩ <;> omega

theorem uniforme (h : RowTable v) (hu : ∀ x, v x ≤ 2^27)
    (hp : ∀ i j, i ≡ j [MOD 3^n] → v i=v j) : Etiquetas v := by
  refine ⟨h,?_,fun x => hu _⟩
  intro x hx
  obtain ⟨i,he⟩ := generador n hx
  have hm : 5*4^i/3 ≡ x/3 [MOD 3^n] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ (0:ℕ))
    apply Nat.ModEq.add_left_cancel' 2
    rw [pow_succ'] at he
    rw [←zero_eq (5*4^i) (cero i),←zero_eq x hx]
    exact he
  unfold raw
  rw [← hp _ _ hm]
  exact propaga h i
where
  zero_eq (z : ℕ) (hz : z%3=2) : z=2+3*(z/3) := by omega

#print axioms generador
#print axioms uniforme
end
end Ratón.Tronco
