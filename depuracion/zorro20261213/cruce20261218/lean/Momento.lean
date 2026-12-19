import Escala

/-!
  Uniformidad sobre cada una de las 6800 progresiones. Se usa que el
  coeficiente restante tras leer los bits iniciales es impar.
-/
namespace Raices.Escala
open Finset Prefijos
variable {n k : ℕ}

theorem momento (a : Prefijos.Arbol) (n : ℕ) :
    ∑ t ∈ vivos a corte n, razon^(a.peso n t) ≤
      razon^(a.peso 0 0)*(1+razon)^n := by
  have h : 0 < razon := lt_trans zero_lt_one positiva
  induction n with
  | zero =>
    have p : Pasa a corte 0 0 := by simp [Pasa]
    simp [vivos,filter_singleton,p]
  | succ n ih =>
    rw [Prefijos.ramas a corte n (fun i => razon^i),pow_succ,←mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro t _
    rw [mul_add,mul_one,←pow_succ]
    apply add_le_add <;> split <;> first | exact le_rfl | positivity

theorem lanzamiento (a : Prefijos.Arbol) (hn : 0<n) :
    (#(vivos a corte n):ℚ)*razon^(corte n) ≤ razon^(a.peso 0 0)*(1+razon)^n := by
  have h : ∀ t ∈ vivos a corte n, corte n ≤ a.peso n t := by
    intro t ht
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (mem_filter.mp ht).2 i (mem_range.mpr (by omega))
  refine le_trans ?_ (momento a n)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun t ht => pow_le_pow_right₀ positiva.le (h t ht)

theorem precio (n k : ℕ) (h : 20*k ≤ n) :
    (2:ℚ)^k*((1+razon)/2)^n*razon^16 ≤ 24*razon^(corte n) := by
  have a : 0 < razon := lt_trans zero_lt_one positiva
  apply le_of_pow_le_pow_left₀ (by decide : (149:ℕ)≠0) (by positivity)
  rw [mul_pow _ (razon^16),mul_pow (24:ℚ), ←pow_mul,←pow_mul]
  have b : 94*n + 16*149 ≤ 880 + corte n*149 := by unfold corte; omega
  refine (mul_le_mul_of_nonneg_right (bloques n k h) (pow_nonneg a.le _)).trans ?_
  rw [←pow_add]
  refine (pow_le_pow_right₀ positiva.le b).trans ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right prefijo (by positivity)

theorem conversion (n k : ℕ) (h : 20*k ≤ n) :
    (2:ℚ)^k*(razon^16*(1+razon)^n) ≤ 24*2^n*razon^(corte n) := by
  have b := precio n k h
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at b
  convert b using 1 <;> ring

theorem poblacion (n k : ℕ) (h : 20*k ≤ n) :
    2^k * numero n 16 ≤ 24 * 2^n := by
  by_cases hn : n=0
  · subst n
    have : k=0 := by omega
    subst k
    decide +kernel
  let a := maximo 0
  have i : a.peso 0 0 = 16 := by
    change Reinicios.peso 16 (Cota.inicio 0 0) + (16-Reinicios.peso 16 0) = 16
    simp [Cota.inicio,Nat.add_sub_of_le (acotar 16 0)]
  have hu : 2^n < 2^(n+2)-1 := by
    have : 0 < 2^n := by positivity
    rw [pow_add]
    omega
  have e : numero n 16 = #(vivos a corte n) := by
    have u := lectura a corte hu
    rw [i,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))] at u
    exact u
  have g := lanzamiento a (Nat.pos_of_ne_zero hn)
  rw [i,←e] at g
  have u := (mul_le_mul_of_nonneg_left g (by positivity : (0:ℚ) ≤ 2^k)).trans
    (conversion n k h)
  rw [←mul_assoc] at u
  have hr : 0 < razon := lt_trans zero_lt_one positiva
  exact_mod_cast le_of_mul_le_mul_right u (pow_pos hr _)

theorem todos {r : ℕ} (hr : r ∈ padres) {n k : ℕ} (h : 20*k ≤ n) :
    2^k * #(pendientePor r n) ≤ 24 * 2^n :=
  (Nat.mul_le_mul_left _ (en_todos hr _)).trans (poblacion n k h)

theorem bloques20 {r : ℕ} (hr : r ∈ padres) (k : ℕ) :
    #(pendientePor r (20*k)) ≤ 24 * 2^(19*k) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^k)
  rw [mul_left_comm,←pow_add, show k+19*k=20*k by omega]
  exact todos hr le_rfl

#print axioms momento
#print axioms precio
#print axioms poblacion
#print axioms todos
#print axioms bloques20
end Raices.Escala
