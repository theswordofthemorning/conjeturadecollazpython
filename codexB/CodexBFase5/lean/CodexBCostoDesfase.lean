import CodexBLogPrecio

/- Codex B · La masa armónica de techos perdidos hasta una fecha
   está pagada por los recíprocos de la trayectoria hasta esa fecha. -/
namespace CodexBCostoDesfase
open Salidas Reinicios CodexBDesfaseV CodexBRecordPrecio CodexBLogPrecio Real Finset
variable {x y i j n b N : ℕ}

def Acota (x n : ℕ) :=
  (∀ i≤n, costo x (techo x n)+log x+rho x i≤log (techo x n)) ∧
  costo x (techo x n)+log x≤saldo x n

theorem paso (p : 0<x) (s : Acota x n) : Acota x (n+1) := by
  have u : techo x n≤techo x (n+1) := by rw [techo];exact le_max_left _ _
  have f := intervalo x (positivo p n) u
  have e (i : ℕ) (h : i≤n) :
      costo x (techo x (n+1))+log x+rho x i≤log (techo x (n+1)) := by
    linarith only [s.1 i h,f]
  have objetivo : costo x (techo x (n+1))+log x≤saldo x (n+1) := by
    have a := s.2.trans (sube p n).1
    rcases le_or_gt (iterar (n+1) x) (techo x n) with l|l
    · rwa [techo,max_eq_left l]
    by_cases h : Record x (n+1)
    · rwa [gratis h]
    obtain ⟨i,t,r⟩ : ∃ i<n+1, ¬Mayor x i (n+1) := by
      by_contra! g
      exact h ⟨by omega,g⟩
    have w : techo x (n+1)=iterar (n+1) x := by rw [techo,max_eq_right l.le]
    unfold saldo
    rw [←w]
    linarith only [e i (by omega),menor r]
  refine ⟨?_,objetivo⟩
  intro i m
  rcases m.eq_or_lt with rfl|l
  · have a := BasesPadres.positivo (n+1) _ p
    have w := Real.log_le_log (by positivity : 0<(iterar (n+1) x:ℝ))
      (by exact_mod_cast domina x (n+1) (n+1) le_rfl :
        (iterar (n+1) x:ℝ)≤techo x (n+1))
    unfold saldo at objetivo
    linarith only [objetivo,w]
  exact e i (by omega)

theorem acota (p : 0<x) (n : ℕ) : Acota x n := by
  induction n with
  | zero => simp [Acota,techo,saldo,iterar,rho,peso,cero]
  | succ n ih => exact paso p ih

theorem cobro (p : 0<x) (h : N≤techo x n) :
    costo x N ≤ ∑ i∈range n, 1/(3*(iterar i x:ℝ)) :=
  (mono x h).trans ((le_sub_iff_add_le.mpr (acota p n).2).trans (total p n))

theorem franja (p : 0<x) (h : N≤techo x n) 
    (g : ∀ i<n, 32^b≤ iterar i x) (r : PrimeraAfin.Inicial n x) :
    costo x N ≤ (928/3)*(29/32:ℝ)^b := by
  apply (cobro p h).trans
  have q := ColaTreinta.total r b g
  unfold ColaTreinta.rec at q
  have a : (∑ i∈range n, 1/(iterar i x:ℝ))≤928*(29/32:ℝ)^b := by
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_mul,
      Rat.cast_ofNat,Rat.cast_pow] using ((Rat.cast_le (K:=ℝ)).mpr q)
  rw [show (928/3)*(29/32:ℝ)^b=(928*(29/32:ℝ)^b)/3 by ring, le_div_iff₀ (by norm_num),sum_mul]
  exact le_trans (sum_le_sum (by intro i _;rw [mul_comm (3:ℝ),div_mul_eq_div_div,div_mul_cancel₀ _ (by norm_num)])) a

end CodexBCostoDesfase

#print axioms CodexBCostoDesfase.acota
#print axioms CodexBCostoDesfase.cobro
#print axioms CodexBCostoDesfase.franja
