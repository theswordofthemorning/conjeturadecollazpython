import Rareza
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
  Un lector puede guardar cualquier estado. Tras una paridad, basta
  que el resto de la entrada sea una progresión de paso impar. En
  particular valen T y la lectura binaria ordinaria.
-/
namespace Baile
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}

structure Juego (α : Type) where
  paso : ℕ → ℕ
  libre : ∀ b<2, ∃ z C, Odd C ∧ ∀ i, paso (b+2*i)=z+C*i
  mueve : α → ℕ → α
  gana : α → ℕ → ℝ
  centra : ∀ s, gana s 1 = -gana s 0
  limita : ∀ s, |gana s 0| ≤ 1/2

namespace Juego
variable {α : Type} (J : Juego α)

def saldo (s : α) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | k+1,x => J.gana s (x%2)+saldo (J.mueve s (x%2)) k (J.paso x)

theorem periodico (s : α) (k : ℕ) : Local k (J.saldo s k) := by
  induction k generalizing s with
  | zero => intro i r; rfl
  | succ k ih =>
    intro i r
    obtain ⟨z,C,_,h⟩ := J.libre (r%2) (by omega)
    have e : 2^(k+1)*i+r = r%2+2*(2^k*i+r/2) := by
      rw [mul_add,add_left_comm,Nat.mod_add_div,pow_succ',mul_assoc]
    have t : J.paso r=z+C*(r/2) := by rw [←h,Nat.mod_add_div]
    rw [saldo,saldo,show (2^(k+1)*i+r)%2=r%2 by rw [pow_succ',mul_assoc,Nat.mul_add_mod],
        t,e,h,show z+C*(2^k*i+r/2)=2^k*(C*i)+(z+C*(r/2)) by ring,ih]

theorem dos_letras (s : α) (u : ℝ) :
    mediaB 1 (inclina (J.gana s) u) ≤ Real.exp (u^2/8) := by
  have h : (J.gana s 0)^2 ≤ (1/2:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (J.limita s) 2
  have he : mediaB 1 (inclina (J.gana s) u) = Real.cosh (u*J.gana s 0) := by
    simp [mediaB,inclina,sum_range_succ,J.centra,Real.cosh_eq]
  rw [he]
  refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg u)]

theorem paso_exacto (s : α) (u : ℝ) (k : ℕ) :
    mediaB (k+1) (inclina (J.saldo s (k+1)) u) =
      mediaB 1 (fun b => inclina (J.gana s) u b *
        mediaB k (inclina (J.saldo (J.mueve s b) k) u)) := by
  let f := inclina (J.saldo s (k+1)) u
  have h (b : ℕ) (hb : b∈range 2) :
      (∑ i∈range (2^k), f (b+2*i)) =
        inclina (J.gana s) u b *
          ∑ i∈range (2^k), inclina (J.saldo (J.mueve s b) k) u i := by
    obtain ⟨z,C,hc,e⟩ := J.libre b (mem_range.mp hb)
    have hu := ((J.periodico (J.mueve s b) k).exp u).gira hc z
    unfold mediaB at hu
    have hs := (div_left_inj' (by positivity : (2:ℝ)^k ≠ 0)).mp hu
    rw [←hs,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold f inclina
    rw [saldo,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hb),e,
        mul_add,Real.exp_add]
  change mediaB (k+1) f = _
  unfold mediaB
  rw [pow_succ' (2:ℕ),suma_rectangular,sum_congr rfl h,pow_one,pow_one,
      pow_succ' (2:ℝ)]
  simp only [←mul_div_assoc,←sum_div]
  field_simp

theorem exponencial (s : α) (u : ℝ) (k : ℕ) :
    mediaB k (inclina (J.saldo s k) u) ≤ Real.exp (u^2/8)^k := by
  induction k generalizing s with
  | zero => simp [mediaB,inclina,saldo]
  | succ k ih =>
    rw [J.paso_exacto,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right (J.dos_letras s u) (by positivity))
    unfold mediaB
    rw [div_mul_eq_mul_div,sum_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_left (ih _) (Real.exp_pos _).le

end Juego

#print axioms Juego.periodico
#print axioms Juego.dos_letras
#print axioms Juego.paso_exacto
#print axioms Juego.exponencial
end
end Baile
