import TrasladoFinito
import NexoReloj

/-!
  Las dos fechas cortas transcurren por encima de B. Se reserva además
  espacio para mover la fecha de llegada a cualquier destino a≤B sin
  exceder 0.00001·log(z/a) de tiempo adicional.
-/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}
variable {H X T D : ℕ}
variable {B : ℕ}

def freno (B : ℕ) := ℓ B + 1 + 2000000

theorem alto (hu : 2^(freno B*d)≤u) (hd : 0<d) :
    B*2^(2000000*d)<u := by
  have hv := Nat.le_mul_of_pos_right (ℓ B+1) hd
  have he := (Nat.lt_pow_succ_log_self (by decide : 1<2) B).trans_le
    (Nat.pow_le_pow_right (by decide) hv)
  refine (Nat.mul_lt_mul_of_pos_right he (by positivity : 0<2^(2000000*d))).trans_le ?_
  rw [←pow_add,←Nat.add_mul]
  exact hu

theorem desde (u i : ℕ) : u ≤ 2^i*collatz^[i] u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc]
    refine ih.trans (Nat.mul_le_mul_left _ ?_)
    unfold collatz
    split <;> omega

theorem previo (hu : 2^(freno B*d)≤u) (hi : i < 2*d) : B < collatz^[i] u := by
  by_contra! e
  have hv := desde u i
  have he := hv.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (by omega : i≤2000000*d)) e)
  rw [Nat.mul_comm] at he
  exact (alto hu (by omega)).not_ge he

theorem elevado (hz : 2^(freno B*d)≤z) (hd : 0<d)
    (ha : 0<a) (hb : a≤B) :
    1300000*(d:ℝ) ≤ Real.log ((z:ℝ)/a) := by
  have he : a*2^(2000000*d) < z :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hb) (alto hz hd)
  have h : (2:ℝ)^(2000000*d) ≤ z/(a:ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr ha),mul_comm]
    exact_mod_cast he.le
  have hu := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) d),Nat.cast_nonneg (α:=ℝ) d]

theorem mueve (hu : 2^(freno B*d)≤u) (hz : 2^(freno B*d)≤z) (h1 : u≤2^d*z)
    (ha : 0<a) (hb : a≤B) (hi : a≤u) (hv : u=z ∨ 0<d)
    (hr : 0≤ρ) (he : ρ≤11) (ht : t ≤ ⌊ρ*Real.log ((u:ℝ)/a)⌋₊) :
    t+2*d ≤ ⌊(ρ+0.00001)*Real.log ((z:ℝ)/a)⌋₊ := by
  have hs : 0≤Real.log ((u:ℝ)/a) := Real.log_nonneg
    ((one_le_div (Nat.cast_pos.mpr ha)).mpr (Nat.cast_le.mpr hi))
  have ht' := Nat.le_floor_iff (mul_nonneg hr hs) |>.mp ht
  apply Nat.le_floor
  push_cast
  rcases Nat.eq_zero_or_pos d with e|e
  · have h : u=z := hv.resolve_right (by omega)
    rw [e,Nat.cast_zero,←h]
    linarith only [hs,ht']
  have h2 : 0<u := lt_of_lt_of_le (by positivity) hu
  have h3 : 0<z := lt_of_lt_of_le (by positivity) hz
  have hq : Real.log ((u:ℝ)/a) ≤ Real.log ((z:ℝ)/a) + d := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
    linarith only [coordenada hu hz h1]
  linarith only [elevado hz e ha hb,ht',mul_le_mul_of_nonneg_left hq hr,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) d)]

end
#print axioms alto
#print axioms desde
#print axioms previo
#print axioms elevado
#print axioms mueve
end Longitud
