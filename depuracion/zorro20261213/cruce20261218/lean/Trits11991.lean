import ArbolUniversal
import CosteFlexible
import Diccionario
import Level.Count.Lift.LiftReceiver

/-!
  Se añade un salto al certificado de cuenta. Basta el polígono
  214 del diccionario. Sólo se usa el dígito dos para el descarte.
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
open Ratón.Flexible Real

set_option maxHeartbeats 9000000 in
theorem ultimo : CubeGain (214-91) 8 285 124 := by
  intro b e c
  exact checked_cube (by decide +kernel)

theorem ampliar (h : Deficit F 2400 8434 417321 111279984) :
    Deficit F 2400 9591 436430 132618176 :=
  cerrar h ultimo (m:=88) (by decide) (by decide)

theorem pequeno (hk : 0<k) (h : (132618176:ℝ) ≤ scaledLoss 11991 k) :
    k ≤ 2^16981 := by
  have hl : 0<log 2 := log_pos (by norm_num)
  rw [scaledLoss,le_div_iff₀ hl,show 11991-1=11990 by decide,log_pow] at h
  have hp : (k:ℝ) ≤ 2^16981 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    push_cast at h ⊢
    linarith only [h,log_three_lt_d9,log_two_gt_d9]
  exact_mod_cast hp

private theorem costo (h : Deficit F 2400 R C X) (hk : 0<bad F 2400 R C 2) :
    (X:ℝ) ≤ scaledLoss (2400+R) (bad F 2400 R C 2) :=
  (scaledLoss_iff hk).mpr (h 2 (.inr rfl))

theorem fallos (h : Deficit F 2400 8434 417321 111279984) :
    bad F 2400 9591 436430 2 ≤ 2^16981 := by
  rcases Nat.eq_zero_or_pos (bad F 2400 9591 436430 2) with he|he
  · rw [he]; exact Nat.zero_le _
  apply pequeno he
  have h' := costo (ampliar h) he
  rw [Nat.cast_ofNat,show 2400+9591=11991 by decide] at h'
  exact h'

#print axioms ultimo
#print axioms ampliar
#print axioms fallos
end
end Ratón.Tronco
