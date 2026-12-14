/- Cada grupo completo gasta r cortes. El último término de un
   prefijo cuenta el cambio a la etiqueta del siguiente grupo. -/
import SumaArmonica
namespace Camaleonas.Huecos
open Salidas Subespacios PasoGiro Finset
variable {n x b h r t k C : ℕ} {c : ℕ → ℕ} {ε : ℝ}

theorem prefijo (hf : PorBloque r C ε) (hx : 0<x) (hb : x<2^b)
    (hh : 0<h) (ha : Admisible x n h c) (ht : t≤n) (hs : cortes t c≤r) :
    suma (b+h+C*h) t (fun i => pago x c i-ε)≤1 := by
  apply unidad (by omega)
  intro u hu
  have he := hf hx hb hh (n:=u) (c:=c) (fun i hi => ha i (by omega))
    ((cortes_mono hu c).trans hs)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  linarith [show (0:ℝ)≤h by positivity]

theorem agrupar (hf : PorBloque r C ε) (hx : 0<x) (hb : x<2^b)
    (hh : 0<h) (ha : Admisible x n h c) (hs : cortes n c<r*k) :
    suma (b+h+C*h) n (fun i => pago x c i-ε)≤k := by
  induction k generalizing n x b c with
  | zero => simp at hs
  | succ k ih =>
    rw [Nat.mul_succ] at hs
    rw [Nat.cast_succ]
    by_cases hu : cortes n c≤r
    · exact (prefijo hf hx hb hh ha le_rfl hu).trans (by simp)
    obtain ⟨t,ht,he⟩ := partir (Nat.le_of_not_ge hu)
    have hv := cortes_suma t (n-t) c
    rw [Nat.add_sub_of_le ht,he] at hv
    have hl := prefijo hf hx hb hh ha ht he.le
    have hw := ih (iterado_positivo hx t) (salida_bits hb t) (adelantar ha ht) (by omega)
    rw [show b+t+h+C*h=b+h+C*h+t by omega] at hw
    simp only [pago_traslado] at hw
    rw [←Nat.add_sub_of_le ht,suma_partir]
    exact (add_le_add hl hw).trans (add_comm _ _).le

theorem cobro (hf : PorBloque r C ε) (hr : 0<r) (hε : 0<ε)
    (hx : 0<x) (hb : x<2^b) (hh : 0<h) (ha : Admisible x n h c) :
    suma (b+h) n (pago x c) ≤ ε*masa (b+h) n+((cortes n c/r:ℕ):ℝ)+1+C := by
  have hi : cortes n c<r*(cortes n c/r+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod (cortes n c) r
    have := Nat.mod_lt (cortes n c) hr
    omega
  have hm := agrupar hf hx hb hh ha hi
  have ht : ∀ i, pago x c i-ε≤1 := by
    intro i
    unfold pago
    split
    · have hv := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr beta_pos.le)
        (show (0:ℝ)≤((iterar i x%2:ℕ):ℝ) by positivity)
      linarith
    · linarith
  have hw := mover (show 0<b+h by omega) ht n (C*h)
  have hd : ((C*h:ℕ):ℝ)/(↑(b+h:ℕ))≤C := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast; gcongr; simp
  have hz : suma (b+h) n (fun i => pago x c i-ε)=
      suma (b+h) n (pago x c)-ε*masa (b+h) n := by
    simp [masa,suma,sum_sub_distrib,mul_sum,div_eq_mul_inv,sub_mul]
  rw [hz] at hw
  rw [Nat.cast_add,Nat.cast_one] at hm
  linarith

#print PorBloque
#print axioms prefijo
#print axioms agrupar
#print axioms cobro
end Camaleonas.Huecos
