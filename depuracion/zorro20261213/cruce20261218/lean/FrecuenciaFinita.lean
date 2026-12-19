import EntradaVisible

/-!
  Tasas con presupuesto de longitud explícito. El traslado a progresiones
  pide un paso adicional del reloj doble en la referencia natural.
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

theorem alta (hn : 3*2^(2^k:ℕ)≤N) (h : y∈arrivals b N) :
    primera 10.42818 b k y := by
  obtain ⟨_,hl,_⟩ := mem_filter.mp h
  exact ⟨fecha_minima h, Nat.le_of_mul_le_mul_left (hn.trans hl.le) (by decide)⟩

theorem relaja (hb : 0<b) (h : primera 10.42818 b k y) : primera 10.42819 b k y := by
  obtain ⟨⟨t,ht,hv⟩,hd⟩ := h
  have hl := Real.log_nonneg ((one_le_div (by positivity : (0:ℝ)<b)).mpr
    (Nat.cast_le.mpr (ht.start le_rfl)))
  exact ⟨⟨t,ht,hv.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right (by norm_num) hl))⟩,hd⟩

theorem cobro_banda (datos : Datos) (hb : Bottom b) (hx : collatz^[k] x=b)
    (hn : inicio b≤N) (hk : 3*2^(2^k:ℕ)≤N) :
    N≤precio b*#{y∈band N | dato x y=b} := by
  refine (datos.fondo hb hn).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y hy
  exact mem_filter.mpr ⟨(marca hy).1,cobra hb hx (relaja hb.1.pos (alta hk hy))⟩

theorem cobro_movil (datos : Datos) (hb : Bottom b) (hx : collatz^[k] x=b)
    (hn : inicio b≤N) (hk : 3*2^(2^(k+1):ℕ)≤N)
    (hs : Hasta (freno b) (precio b) N M a) :
    N≤2*precio b*cantidadAP (fun y => dato x y=b) N M a := by
  have ht := efectivo (trasladada (k:=k) hb.1.pos) (by unfold freno;omega)
    (Nat.mul_pos (Nat.two_pow_pos 424738) hb.1.pos : 1≤precio b) hs
  apply le_trans _ (Nat.mul_le_mul_left _ (amplia fun _ h => cobra hb hx h))
  apply ht
  intro B hB
  refine (datos.fondo hb (hn.trans hB)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,alta (hk.trans hB) hy⟩

#print axioms alta
#print axioms relaja
#print axioms cobro_banda
#print axioms cobro_movil
end
end Futuro
