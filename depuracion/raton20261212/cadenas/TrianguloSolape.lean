/- Cada posición de la primera columna del triángulo paga todos
   los productos con posiciones posteriores, incluido el propio. -/
import SolapePesado
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset
variable {x b u r t : ℕ}

theorem triangulo (r : ℕ) (f : ℕ → ℝ) (ha : Antitone f) (hn : ∀ i, 0≤f i) :
    (∑ i ∈ range r, f i)^2+(∑ i ∈ range r, (f i)^2) ≤
      2*∑ i ∈ range r, ↑(r-i:ℕ)*(f i)^2 := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    have hh := ih (fun i => f (i+1)) (fun i j h => ha (Nat.succ_le_succ h)) (fun _ => hn _)
    have hv : ∑ i ∈ range r, f (i+1)≤(r:ℝ)*f 0 := by
      refine (sum_le_sum (s:=range r) (g:=fun _ => f 0)
        (fun i _ => ha (Nat.zero_le (i+1)))).trans ?_
      simp
    have hw := mul_le_mul_of_nonneg_left hv (hn 0)
    rw [sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ]
    nlinarith

theorem bits_solape (hu : 2^r < iterar u x+1) (ht : t<r) :
    r-t≤(iterar (u+t) x).log2 := by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_log_of_pow_le (by decide)
  have hi := altura_inversa t (iterar u x)
  rw [←sumar] at hi
  by_contra! he
  have hv := Nat.mul_le_mul_left (2^t) he
  rw [←pow_add,Nat.add_sub_of_le ht.le] at hv
  exact (hu.trans_le hi).not_ge hv

noncomputable def carga (x b t : ℕ) := ((iterar t x).log2:ℝ)/((b:ℝ)+t)^2

theorem pago_triangular (hb : 0<b) (hu : 2^r < iterar u x+1) :
    (masa (b+u) r)^2≤2*∑ t ∈ Ico u (u+r), carga x b t := by
  let f := fun i : ℕ => 1/(((b+u:ℕ):ℝ)+i)
  have ha : Antitone f := by
    intro i j h
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hv := triangulo r f ha (by intro i; unfold f; positivity)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  refine (le_add_of_nonneg_right (by apply sum_nonneg; intros; positivity)).trans
    (hv.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)))
  intro i h
  have hi := bits_solape hu (mem_range.mp h)
  unfold f carga
  rw [one_div,inv_pow,←div_eq_mul_inv]
  push_cast
  rw [add_assoc]
  gcongr

#print axioms triangulo
#print axioms bits_solape
#print axioms pago_triangular
end Camaleonas.Repeticiones
