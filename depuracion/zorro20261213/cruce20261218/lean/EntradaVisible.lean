import LimiteVisible
import ControlMinimo

/-!
  La fecha de la órbita de referencia es un parámetro. Las cotas se
  aplican a todo fondo alcanzado en ese prefijo.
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
open Longitud Power
variable {L : ℕ}
local notation "ℓ" => Ritmo.rango
variable {V : ℕ → ℕ}
variable {A R : ℕ → ℕ}

variable {ρ : ℝ}
def primera (ρ : ℝ) (b k y : ℕ) := Entra ρ b b y ∧ 2^(2^k:ℕ)≤y

theorem fecha_minima (h : y∈arrivals b N) : Entra 10.42818 b b y := by
  obtain ⟨_,_,_,hl,⟨i,hi,he⟩,_⟩ := mem_filter.mp h
  have ht : ∃ i, collatz^[i] y=b := ⟨i,he⟩
  refine ⟨Nat.find ht,⟨Nat.find_spec ht,?_⟩,(Nat.find_min' ht he).trans hi⟩
  exact fun j hj => lt_of_le_of_ne (hl j) (fun hv => Nat.find_min ht hj hv.symm)

theorem eleva_tiempo (h : Nexo (freno b) y z) (ha : 2^(2^(k+1):ℕ)≤y) : 2^(2^k:ℕ)≤z := by
  obtain ⟨d,_,hz,ht,_⟩ := h
  have hd : 2^d ≤ z := (Nat.pow_le_pow_right (by decide)
    (show d≤freno b*d from Nat.le_mul_of_pos_left _ (by unfold freno;omega))).trans hz
  have hh := ha.trans (ht.trans (Nat.mul_le_mul_right z hd))
  rw [pow_succ,pow_mul,sq] at hh
  by_contra! h'
  exact hh.not_gt (Nat.mul_self_lt_mul_self h')

theorem trasladada (hb : 0<b) :
    Pasa (freno b) (primera 10.42818 b (k+1)) (primera 10.42819 b k) := by
  have ht := Longitud.primero hb le_rfl (by norm_num : (0:ℝ)≤10.42818) (by norm_num)
  rw [show (10.42818:ℝ)+0.00001=10.42819 by norm_num] at ht
  rintro y z h ⟨h1,h2⟩
  exact ⟨ht _ _ h h1,eleva_tiempo h h2⟩

theorem cobra (hb : Bottom b) (hx : collatz^[k] x=b)
    (h : primera 10.42819 b k y) : dato x y=b := by
  obtain ⟨⟨i,hi,ht⟩,hd⟩ := h
  have he := ht.trans (reloj_largo hb.1.pos (hi.start le_rfl))
  have hv : k≤Lector.doble y :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) hd)
  have hr : reconoce x y (Lector.largo y) (Lector.doble y) := lee.mpr ⟨i,he,k,hv,hi.1.trans hx.symm⟩
  rw [dato,cobro,ite_eq_left hr,observa]
  have hu : minimo y=b := entrada.mpr ⟨⟨i,hi⟩,posterior (suelo hb)⟩
  exact le_antisymm ((observed_le he _).trans_eq hi.1) (hu.symm.trans_le (inferior _ _))

#print axioms fecha_minima
#print axioms eleva_tiempo
#print axioms trasladada
#print axioms cobra
end
end Futuro
