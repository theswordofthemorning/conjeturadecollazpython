import CobroDeExtremos
import Level.Five.ClockCount

/-!
  Una cuenta válida desde escalas pequeñas con el mismo umbral, banda,
  primera entrada y plazos que en Level.Descent.Base.Entry.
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
open CollatzLocal.Fold Gate Ceiling
open Five

theorem entradas (hb : Odd b) (hu : ¬3 ∣ b) (hbH : b≤H) (hk : 0<k)
    (hn : 2^(5*k+13)*H≤N) :
    ∃ S : Finset ℕ, (∀ z∈S, N<3*z ∧ z<N ∧ Odd z ∧ Enters H b z) ∧
      2^(4*k) ≤ 224*S.card := by
  obtain ⟨a,t,ha,ha',hl,hr,ht⟩ := lift_shift hb hu hbH 0
  simp only [pow_zero,one_mul] at hl hr
  have hv : 1<a := by have := hb.pos;omega
  obtain ⟨F,hf,_,hf'⟩ := muchos hv ha ha' hk
  have por (x : ℕ) (hx : x∈F) :
      ∃ z, N<3*z ∧ z<N ∧ Odd z ∧ Enters H b z ∧ collatzAccel^[2] z=x := by
    obtain ⟨r,s,c,h,hi⟩ := hf x hx
    have hg : 256*x≤N := by
      calc
        _ ≤ 256*(2^(5*k)*(32*H)) :=
          Nat.mul_le_mul_left _ ((interior h hi).le.trans (Nat.mul_le_mul_left _ hr))
        _ = 2^(5*k+13)*H := by rw [pow_add];ring
        _ ≤ _ := hn
    obtain ⟨z,h1,h2,ho,hs,e,he,ht',hz⟩ := poner h.impar h.unidad hg
    exact ⟨z,h1,h2,ho,protege h hb ha ht (by omega) hbH ho he ht' hs hz,hs.llega⟩
  choose! f hF using por
  refine ⟨F.image f,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2,h3,h4,_⟩ := hF x hx
    exact ⟨h1,h2,h3,h4⟩
  have hI : Set.InjOn f (↑F) := by
    intro x hx y hy he
    have hh := (hF x hx).2.2.2.2
    rw [he,(hF y hy).2.2.2.2] at hh
    exact hh.symm
  rwa [card_image_of_injOn hI]

theorem uno (hk : 0<k) (hn : 2^(5*k+13)≤N) :
    2^(4*k) ≤ 224*#(clockBand N) := by
  obtain ⟨S,hS,h⟩ := entradas (N:=N) (b:=1) (H:=1) (by decide) (by decide)
    le_rfl hk (by rwa [mul_one])
  apply h.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨h1,h2,h3,⟨i,hi,_,ht⟩,hf⟩ := hS z hz
  rw [Nat.cast_one,div_one] at ht hf
  exact mem_filter.mpr ⟨mem_range.mpr h2,h1,h3,hf,i,Nat.le_floor ht,hi⟩

#print axioms entradas
#print axioms uno
end
end Rapidez
