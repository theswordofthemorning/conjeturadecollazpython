import CodexBVentanaPotencias
import CodexBCostoDesfase

/- Codex B · En una primera llegada la altura y la parte
   multiplicativa difieren en un factor absolutamente acotado.
   Cuando se subió, el primer +1 deja además un margen estricto. -/
namespace CodexBAlturaPrecio
open Salidas Reinicios Finset Real CodexBLogPrecio CodexBArbolCima
variable {x y b j i P : ℕ}

theorem inicial (u : Llega b j x) : PrimeraAfin.Inicial j x := by
  intro i h e
  exact (u.2 _ h).not_gt (by rw [e,u.1];omega)

theorem cota (u : Llega b j x) :
    2^j*(b+1)≤3^peso j x*(2^620*x) := by
  have p := pos (fin u)
  have t := ColaTreinta.total (inicial u) 0 (fun _ _=>BasesPadres.positivo _ _ p)
  unfold ColaTreinta.rec at t
  have a : (∑ i∈range j, 1/(iterar i x:ℝ))≤928 := by
    simpa only [pow_zero,mul_one,Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
      Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr t)
  have w : 3*(∑ i∈range j, 1/(3*(iterar i x:ℝ)))≤928 := by
    rw [mul_sum]
    apply le_trans _ a
    refine sum_le_sum (fun i _=>?_ )
    rw [mul_comm (3:ℝ) (iterar i x),div_mul_eq_div_div,mul_div_cancel₀ _ (by norm_num)]
  have m : (1:ℝ)/2 ≤ log 2 := by
    simpa [one_add_one_eq_two] using CodexBDesfaseV.log_paso (b:=1) (by decide)
  have g := total p j
  unfold saldo rho at g
  rw [u.1] at g
  have r : (2:ℝ)^j*↑(b+1)≤3^peso j x*(2^620*(x:ℝ)) := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow (2:ℝ) 620]
    norm_num only [Nat.cast_ofNat]
    linarith only [w,m,g]
  exact_mod_cast r

theorem margen (p : x< iterar j x) :
    3^peso j x*(3*x+1) ≤ 2^j*(3*iterar j x) := by
  induction j generalizing x with
  | zero => rw [iterar] at p;omega
  | succ j ih =>
    have h := BasesPadres.cota j (T x)
    rw [iterar,peso,pow_add,pow_succ']
    rcases show x%2=0 ∨ x%2=1 by omega with g|g
    · have l : 2*T x=x := by rw [T,ite_eq_left g];omega
      rw [g,pow_zero,one_mul]
      rw [iterar] at p
      have r := ih (x:=T x) (by omega)
      linarith only [r,congrArg (fun z=>3^peso j (T x)*z) l,Nat.zero_le (3^peso j (T x))]
    have l : 2*T x=3*x+1 := by rw [T,ite_eq_right (by omega : x%2≠0)];omega
    rw [g,pow_one,←l]
    linarith only [h]

end CodexBAlturaPrecio

#print axioms CodexBAlturaPrecio.inicial
#print axioms CodexBAlturaPrecio.cota
#print axioms CodexBAlturaPrecio.margen
