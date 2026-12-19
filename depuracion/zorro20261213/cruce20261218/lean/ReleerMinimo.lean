import PlazoGeneral
import SeisPesos
import NaturalMinimo

/-!
  La lectura de un mínimo en y se conserva en cada antepasado de T y
  que tenga altura suficiente para pagar el prefijo.
-/
namespace Destino
open Finset CollatzLocal Narrow Compact Fold Fold.Header FourRoute
open CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
variable {x y z u v a b c d i j k m t s r D R P B N M : ℕ}
variable {L Q e h : ℕ}
open Salidas Reinicios Longitud Raices Five
variable {X Y K : ℕ}
open IgualdadIdentitaria Ratón.Tronco Power Descent CollatzPosDens
local notation "clk" => CollatzLocal.Power.clock
set_option exponentiation.threshold 1000000

theorem reloj_paga (hy : 0<y) (hf : 2^b*y≤x) (hd : d≤2*b) :
    clk x d + Lector.largo y ≤ Lector.largo x := by
  have hl : b+Nat.log 2 y ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) (by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hy.ne')).trans hf)
  have ht := cuenta_reloj x (le_refl d)
  unfold Lector.largo
  omega

theorem dos_pasos (ho : Odd m) : collatz^[2] m=tmap m :=
  two_steps (by rw [Nat.odd_iff] at ho;omega)

theorem tope_dos (ho : Odd m) (hj : j≤2) : collatz^[j] m ≤ 3*m+1 := by
  interval_cases j
  · change m≤3*m+1;omega
  · change collatz m≤3*m+1
    rw [collatz_of_odd ho]
  rw [dos_pasos ho]
  have hh := (impar ho).2.1
  omega

theorem repetir_lectura (hm : Minimo m) (hy : Odd y) (hv : 3*m+1<y)
    (hr : dos k y=m) (hd : d≤2*b) (hf : 2^b*tmap y≤x)
    (he : tmap^[d] x=tmap y) : dos k x=m := by
  unfold dos at hr
  have ha : m ∈ Lector.visibles y (Lector.largo y) 2 k :=
    hr ▸ Lector.leido (x:=y) (a:=Lector.largo y) (b:=2) (d:=k) (hr.symm ▸ hm.1.ne')
  obtain ⟨hc,hp,i,hi,j,hj,hc'⟩ := Lector.lectura.mp ha
  have hv' : 2 ≤ i := by
    have hs := tope_dos (impar_min hm) hj
    rw [←hc'] at hs
    by_contra! h
    interval_cases i
    · change y≤_ at hs;omega
    change collatz y≤_ at hs
    rw [collatz_of_odd hy] at hs
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hv'
  have hg := reloj_paga hy.pos ((Nat.mul_le_mul_left _ (impar hy).1).trans hf) hd
  refine Lector.coincide hm (Lector.lectura.mpr ⟨hc,hp,a+clk x d,by omega,j,hj,?_⟩)
  rw [Function.iterate_add_apply,ordinary,show Slide.advance x d=tmap y from he,
      ←dos_pasos hy,←Function.iterate_add_apply,Nat.add_comm a,hc']

#print axioms reloj_paga
#print axioms dos_pasos
#print axioms tope_dos
#print axioms repetir_lectura
end
end Destino
