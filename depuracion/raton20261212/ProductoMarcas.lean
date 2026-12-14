/- Error acumulado por las dos ramas al medir las marcas en las coordenadas 8x+1. -/
import SumaMarcas

namespace Extensiones
open Salidas TresUnos Finset

noncomputable def factor (x : ℕ) : ℝ :=
  2*(8*(T x:ℝ)+1)/(3^(x%2)*(8*(x:ℝ)+1))

noncomputable def logMarca (b t : ℕ) : ℝ :=
  Real.log (2^t*(8*(iterar t (U b):ℝ)+1)/3^(2*b+peso t (U b)))

theorem crece_factor (x : ℕ) : 1 < factor x := by
  unfold factor
  apply (one_lt_div (by positivity)).mpr
  exact_mod_cast show 3^(x%2)*(8*x+1)<2*(8*T x+1) by
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> unfold T <;> rw [h] <;> simp <;> omega

theorem poco_factor {x : ℕ} (hx : 0<x) : Real.log (factor x) ≤ 1/(x:ℝ) := by
  have ht : x * (2*(8*T x+1)) ≤ (x+1)*(3^(x%2)*(8*x+1)) := by
    rw [add_one_mul]
    have hv : 2*(8*T x+1) ≤ 3^(x%2)*(8*x+1)+7 := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> unfold T <;> rw [h] <;> simp <;> omega
    have hd := Nat.mul_le_mul_left x hv
    rw [Nat.mul_add x _ 7] at hd
    have := Nat.le_mul_of_pos_left (8*x+1) (Nat.pow_pos (by decide : 0<3) (n:=x%2))
    omega
  have hy : 0<(x:ℝ) := by exact_mod_cast hx
  apply (Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (crece_factor x))).trans
  rw [sub_le_iff_le_add]
  conv => rhs; rhs; rw [←div_self (ne_of_gt hy)]
  unfold factor
  rw [←add_div,div_le_div_iff₀ (by positivity) hy, mul_comm _ (x:ℝ),add_comm (1:ℝ)]
  exact_mod_cast ht

theorem ajuste_cero (b : ℕ) : logMarca b 0=0 := by
  have h : 8*(U b:ℝ)+1=(3:ℝ)^(2*b) := by
    rw [pow_mul]
    norm_num
    exact_mod_cast nueve b
  unfold logMarca
  simp only [pow_zero,iterar,peso,Nat.add_zero,one_mul,h,div_self (by positivity : (3:ℝ)^(2*b)≠0),
    Real.log_one]

theorem paso_ajuste (b t : ℕ) :
    logMarca b (t+1)=logMarca b t+Real.log (factor (iterar t (U b))) := by
  unfold logMarca factor
  rw [sumar t 1, InicioTernario.peso_suma t 1]
  simp only [iterar,peso,Nat.zero_add]
  rw [←Real.log_mul (by positivity) (by positivity)]
  congr 1
  rw [pow_succ,←Nat.add_assoc,pow_add _ (2*b+peso t (U b))]
  have hp : 8*(iterar t (U b):ℝ)+1≠0 := by positivity
  field_simp

theorem ajuste_estricto (b : ℕ) : StrictMono (logMarca b) := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [paso_ajuste]
  exact lt_add_of_pos_right _ (Real.log_pos (crece_factor _))

theorem ajuste_igual {i b t : ℕ} (he : marca t i=marca t b) :
    logMarca i t=logMarca b t := by
  simp only [marca,Prod.mk.injEq] at he
  unfold logMarca
  rw [he.1,he.2]

theorem acotar_ajuste {b t m : ℕ} (hi : Simple (U b) t)
    (hx : ∀ j, j<t → 2^(100*m)≤ iterar j (U b)) :
    logMarca b t * 2^m ≤ 2*topeS := by
  have hh : logMarca b t ≤ ∑ j ∈ range t, (1:ℝ)/iterar j (U b) := by
    clear hi
    induction t with
    | zero => simp [ajuste_cero]
    | succ k ih =>
      rw [paso_ajuste,sum_range_succ]
      exact add_le_add (ih (fun j hj => hx j (by omega)))
        (poco_factor (lt_of_lt_of_le (Nat.two_pow_pos _) (hx k (by omega))))
  exact le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) (suma_simple hi hx)

theorem ajuste_periodico {b i j : ℕ} (h : i<j)
    (he : iterar i (U b)=iterar j (U b)) (c : ℝ) :
    ∃ k, c<logMarca b k := by
  let y := iterar i (U b)
  have hp : 0<Real.log (factor y) := Real.log_pos (crece_factor y)
  have hv (n : ℕ) : ∃ k, iterar k (U b)=y ∧ (n:ℝ)*Real.log (factor y) ≤ logMarca b k := by
    induction n with
    | zero =>
      refine ⟨i,rfl,?_⟩
      simpa [ajuste_cero] using (ajuste_estricto b).monotone (Nat.zero_le i)
    | succ n ih =>
      obtain ⟨k,hk,hh⟩ := ih
      have ht : iterar (j-i) y=y := by
        unfold y
        rw [←sumar,Nat.add_sub_of_le (Nat.le_of_lt h)]
        exact he.symm
      refine ⟨k+(j-i),by rw [sumar,hk,ht],?_⟩
      apply le_trans _ ((ajuste_estricto b).monotone (by omega : k+1≤k+(j-i)))
      rw [paso_ajuste,hk,Nat.cast_succ,add_one_mul]
      exact add_le_add_left hh _
  obtain ⟨n,hn⟩ := exists_nat_gt (c/Real.log (factor y))
  obtain ⟨k,_,hk⟩ := hv n
  exact ⟨k,lt_of_lt_of_le ((div_lt_iff₀ hp).mp hn) hk⟩

#print axioms crece_factor
#print axioms poco_factor
#print axioms paso_ajuste
#print axioms acotar_ajuste
#print axioms ajuste_periodico
end Extensiones
