import TechoRapido
import Level.Five.BlockTrace

/-!
  La reserva s−2r en bits es compartida por todos los pasos de la
  rama. Se puede consumir un bit en una inversión con e=1.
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

def Reserva (a x r s : ℕ) :=
  2^s*(a-1)+3^r*2^(s-2*r) ≤ 3^r*x ∧ 3^r*x ≤ 2^s*a

theorem mayor (ha : 1<a) (hr : 0<r) (hs : 2*r≤s) (h : Reserva a x r s) : a<x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=3^r)
  have ht : 3^r < 2^s := by
    have hl := Nat.pow_lt_pow_left (by decide : 3<4) hr.ne'
    rw [show (4:ℕ)=2^2 by decide,←pow_mul] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) hs)
  calc
    _ = 3^r*(a-1)+3^r*1 := by rw [←mul_add,Nat.sub_add_cancel (by omega : 1≤a)]
    _ < 2^s*(a-1)+3^r*2^(s-2*r) := Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right ht (by omega)) (Nat.mul_le_mul_left _ (Nat.two_pow_pos _))
    _ ≤ _ := h.1

theorem actualiza (hs : 2*r≤s) (he : 2*(r+1)≤s+e)
    (h : Reserva a x r s) (hy : 3*y+1=2^e*x) :
    Reserva a y (r+1) (s+e) := by
  have hl : 3^(r+1)*y + 3^r = 2^e*(3^r*x) := by
    rw [pow_succ,mul_assoc,←mul_add_one,hy,mul_left_comm]
  constructor
  · apply Nat.le_of_add_le_add_right (b:=3^r)
    rw [hl,add_assoc,pow_succ, mul_assoc (3^r) 3,←mul_add_one]
    refine le_trans ?_ (Nat.mul_le_mul_left _ h.1)
    rw [mul_add (2^e),←mul_assoc (2^e),←pow_add,Nat.add_comm e s,mul_left_comm (2^e),
      ←pow_add,show e+(s-2*r)=(s+e-2*(r+1))+2 by omega,pow_add 2 _ 2]
    have := Nat.two_pow_pos (s+e-2*(r+1))
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by norm_num;omega)) _
  calc
    _ ≤ 3^(r+1)*y+3^r := Nat.le_add_right _ _
    _ = _ := hl
    _ ≤ _ := by rw [Nat.add_comm s,pow_add (2:ℕ) e s,mul_assoc];exact Nat.mul_le_mul_left _ h.2

theorem apta (he : e∈hijos x c) :
    0<e ∧ e≤12 ∧ 2≤c+e ∧ Odd (hijo x e) ∧ ¬3 ∣ hijo x e ∧
      3*hijo x e+1=2^e*x := by
  obtain ⟨hh,hv⟩ := mem_filter.mp he
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  obtain ⟨h3,h4⟩ := of_decide_eq_true hv
  have hd : 2 ∣ 2^e*x := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rw [Nat.odd_iff]
  unfold hijo
  omega

theorem distingue (he : e∈hijos x c) (hi : i∈hijos x c)
    (h : hijo x e=hijo x i) (hx : 0<x) : e=i := by
  have hv := (apta he).2.2.2.2.2
  rw [h,(apta hi).2.2.2.2.2] at hv
  exact (Nat.pow_right_injective (by decide : 2≤2)) (Nat.eq_of_mul_eq_mul_right hx hv.symm)

#print axioms mayor
#print axioms actualiza
#print axioms apta
#print axioms distingue
end
end Rapidez
