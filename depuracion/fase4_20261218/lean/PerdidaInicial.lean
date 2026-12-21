import UsoVentanas
import ColaTreinta

/- En una primera visita se controla el logaritmo de la corrección
   acumulada mediante el recuento de regresos bajo cada techo. -/
namespace Visitas
open Salidas Reinicios Real Finset PrimeraAfin
noncomputable section
variable {j m x : ℕ}

theorem pasa_lam : lam * log 2 = log 3 := by
  rw [lam,logb,div_mul_cancel₀ _ (ne_of_gt (log_pos (by norm_num : (1:ℝ)<2)))]

theorem paso_real (h : 0<x) :
    (1-lam*(x%2:ℕ))*log 2 + log (T x:ℝ) ≤ log x + (1/x)/3 := by
  have p : (0:ℝ)<T x := by exact_mod_cast (show 0<T x by unfold T; split <;> omega)
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have a : (2:ℝ)*T x=x := by exact_mod_cast (show 2*T x=x by simp [T,e];omega)
    have k := congrArg log a
    rw [log_mul (by norm_num) p.ne'] at k
    rw [e,Nat.cast_zero,mul_zero,sub_zero,one_mul,k]
    exact le_add_of_nonneg_right (by positivity)
  · have a : (2:ℝ)*T x=3*(x:ℝ)+1 := by
      exact_mod_cast (show 2*T x=3*x+1 by simp [T,e];omega)
    have v : (0:ℝ)<x := by exact_mod_cast h
    have f : 3*(x:ℝ)+1=3*x*(1+1/(3*(x:ℝ))) := by field_simp
    have k := congrArg log (a.trans f)
    have u : (0:ℝ)<1+1/(3*(x:ℝ)) := by positivity
    rw [log_mul (by norm_num) p.ne',log_mul (by positivity) u.ne',
        log_mul (by norm_num) v.ne'] at k
    have b : 1/(3*(x:ℝ))=1/x/3 := by field_simp
    rw [e,Nat.cast_one,mul_one,sub_mul,one_mul,pasa_lam,←b]
    linarith only [k,log_le_sub_one_of_pos u]

theorem acumulada (h : 0<x) (j : ℕ) :
    perdida j x * log 2 + log (iterar j x:ℝ) ≤
      log x + (∑ i∈range j, 1/(iterar i x:ℝ))/3 := by
  induction j generalizing x with
  | zero => simp [iterar,cero]
  | succ j ih =>
    have t : 0<T x := by unfold T; split <;> omega
    have k := ih t
    rw [perdida_suma,iterar,sum_range_succ']
    simp only [iterar]
    linarith only [k,paso_real h]

theorem carga (h : 0<x) (v : Inicial j x) :
    (∑ i∈range j, 1/(iterar i x:ℝ)) ≤ 928 := by
  have g : ColaTreinta.rec j x ≤ 928 := by
    simpa using ColaTreinta.total v 0 (fun i _ => Precio.positivo h)
  have f : (ColaTreinta.rec j x:ℝ) ≤ 928 := by exact_mod_cast g
  simpa only [ColaTreinta.rec,Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using f

theorem perdida_inicial (h : 0<x) (v : Inicial j x)
    (l : x ≤ 2^m * iterar j x) : perdida j x ≤ (m:ℝ)+500 := by
  have f := acumulada h j
  have g := carga h v
  have u : (0:ℝ) < iterar j x := by exact_mod_cast Precio.positivo (i:=j) h
  have b := log_le_log (by exact_mod_cast h : (0:ℝ)<x)
    (by exact_mod_cast l : (x:ℝ)≤2^m*iterar j x)
  rw [log_mul (by positivity) u.ne',log_pow] at b
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
  linarith only [f,g,b,log_two_gt_d9]

theorem impar_inicial (h : 0<x) (v : Inicial j x) (l : x≤2^m)
    (r : Regular m x) (p : m≤2*j) (t : 300000≤m)
    (o : x%2=1) (u : iterar j x%2=1) :
    delta * peso j x + (m:ℝ)/200 < unos j x :=
  larga_siracusa r p t (perdida_inicial h v (l.trans
    (Nat.le_mul_of_pos_right _ (Precio.positivo h)))) o u

end
end Visitas

#print axioms Visitas.acumulada
#print axioms Visitas.carga
#print axioms Visitas.perdida_inicial
#print axioms Visitas.impar_inicial
