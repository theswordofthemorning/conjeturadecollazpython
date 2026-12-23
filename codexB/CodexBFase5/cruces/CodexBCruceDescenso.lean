import CodexBBandaFuga

/- Codex B · La primera bajada estricta de C bajo un umbral es una
   división. Se conservan fecha y peso y se controla el error de
   todos los +1 por la suma de recíprocos de Fase 4. -/
namespace CodexBCruceDescenso
open Salidas Reinicios Real Finset CodexBLogPrecio
variable {x t d : ℕ} {F : ℝ}

theorem mapa (d x : ℕ) : collatz^[d+peso d x] x=iterar d x :=
  CodexBSaldoAtajo.mapa _ _

theorem baja (t : ℕ) (v : (collatz^[t] x:ℝ)<F)
    (e : ∀ i<t, F≤(collatz^[i] x:ℝ)) :
    ∃ d, d+peso d x=t ∧ iterar d x=collatz^[t] x ∧ PrimeraAfin.Inicial d x := by
  have h : ∃ d, t≤d+peso d x := ⟨t,Nat.le_add_right _ _⟩
  let k := Nat.find h
  have u : t≤k+peso k x := Nat.find_spec h
  have a (i : ℕ) (p : i<k) : i+peso i x<t := Nat.lt_of_not_ge (Nat.find_min h p)
  have q : k+peso k x=t := by
    by_contra g
    have l : 0<k := by
      by_contra! f
      rw [Nat.eq_zero_of_le_zero f,peso] at u g
      omega
    obtain ⟨i,w⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    have p := a i (by omega)
    rw [w,CodexBImparesDistintos.peso_uno] at g u
    have b : t=i+peso i x+1 := by omega
    have r : iterar i x%2=1 := by omega
    have le := e _ p
    rw [mapa] at le
    rw [b,Function.iterate_succ_apply',mapa] at v
    have f : collatz (iterar i x)=3*iterar i x+1 := Hienas.C_impar r
    rw [f] at v
    push_cast at v
    linarith only [v,le,Nat.cast_nonneg (α:=ℝ) (iterar i x)]
  have s : iterar k x=collatz^[t] x := by rw [←mapa,q]
  refine ⟨k,q,s,?_⟩
  intro j p c
  have g := e _ (a j p)
  rw [mapa,c,s] at g
  exact v.not_ge g

theorem logaritmo (p : 0<x) (h : PrimeraAfin.Inicial d x) :
    log x≤log (iterar d x)+(d:ℝ)*log 2-(peso d x:ℝ)*log 3 ∧
    log (iterar d x)+(d:ℝ)*log 2-(peso d x:ℝ)*log 3≤log x+928 := by
  have t := ColaTreinta.total h 0 (fun _ _=>BasesPadres.positivo _ _ p)
  unfold ColaTreinta.rec at t
  have b : (∑ i∈range d, 1/(iterar i x:ℝ))≤928 := by
    simpa only [pow_zero,mul_one,Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
      Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr t)
  have w : 3*(∑ i∈range d, 1/(3*(iterar i x:ℝ)))≤928 := by
    rw [mul_sum]
    apply le_trans _ b
    refine sum_le_sum (fun i _=>?_ )
    rw [mul_comm (3:ℝ) (iterar i x),div_mul_eq_div_div,mul_div_cancel₀ _ (by norm_num)]
  have g := total p d
  have f : saldo x 0≤saldo x d :=
    (monotone_nat_of_le_succ (fun j=>(sube p j).1)) (Nat.zero_le d)
  have r : saldo x 0=log x := by simp [saldo,rho,peso,iterar]
  rw [r] at f
  unfold saldo rho at g f
  rw [log_pow,log_pow] at g f
  constructor <;> linarith only [w,g,f]

end CodexBCruceDescenso
#print axioms CodexBCruceDescenso.baja
#print axioms CodexBCruceDescenso.logaritmo
