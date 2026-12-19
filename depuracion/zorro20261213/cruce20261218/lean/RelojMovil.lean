import Elegidas

/-! Comparación a reloj clásico tras la coincidencia de los dos estados. -/
namespace Seleccion
open Finset Filter Topology CollatzLocal CollatzLocal.Power CollatzLocal.Narrow.TailDensity
open CollatzLocal.Descent Auditoria Auditoria.Arbol TresPistas
open scoped Classical
noncomputable section
local notation "ℓ" => Ritmo.rango
variable {M N k C x y a b d : ℕ} {U V F : ℕ → Prop} {p : ℝ} {r : ℕ → ℕ}
variable {A : ℕ → ℕ} {R : ℕ → ℕ → ℕ}
open CollatzLocal.Slide CollatzLocal.Rival
variable {i t H : ℕ} {δ ε : ℝ}

theorem al_unirse (hxy : x≤y) (e : juntas k x (0,0) (0,y-x)) (hi : clock x k ≤ i) :
    collatz^[i] y = collatz^[i] x := by
  have h := palabra e (y:=x) rfl
  simp only [levanta,add_zero,Nat.add_sub_of_le hxy,zero_add] at h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hu : clock x k = clock y k := by
    rw [clock,clock,RelojesLibres.impares,RelojesLibres.impares,h.2]
  rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,
    ordinary,hu,ordinary,RelojesLibres.recorrido,RelojesLibres.recorrido,h.1]

theorem antes (hx : 0<x) (i : ℕ) :
    0 < collatz^[i] x ∧ |Real.log (collatz^[i] x)+speed*i-Real.log x| ≤ 3*i := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    obtain ⟨hp,he⟩ := Ritmo.regular_step ih.1
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    refine ⟨hp,abs_le.mpr ?_⟩
    have hu := abs_le.mp ih.2
    rw [abs_le] at he
    constructor <;> linarith only [hu.1,hu.2,he.1,he.2]

theorem costo_reloj (hc : 6 ≤ δ*C*Real.log 2)
    (hδ : 0<δ) (hx : 2^(C*k) ≤ x) :
    3*(clock x k:ℝ) ≤ δ*Real.log x := by
  have hu : (clock x k:ℝ) ≤ 2*k := by
    unfold clock
    exact_mod_cast (show k+oddCount x k ≤ 2*k by have := count_le x k; omega)
  have ht := Real.log_le_log (by positivity : (0:ℝ)<((2:ℕ)^(C*k):ℕ))
    (Nat.cast_le (α:=ℝ) |>.mpr hx)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul] at ht
  linarith only [hu,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left ht hδ.le]

theorem reloj_bajo (ht : |speed*t-Real.log x| ≤ δ*Real.log x)
    (hu : 3*(clock x k:ℝ) ≤ δ*Real.log x) (hd : δ ≤ 1/4) : clock x k ≤ t := by
  have hb := mul_le_mul_of_nonneg_right hd (Real.log_natCast_nonneg x)
  have hs := mul_le_mul_of_nonneg_right speed_bounds.2 (Nat.cast_nonneg (α:=ℝ) t)
  apply Nat.cast_le (α:=ℝ) |>.mp
  linarith only [hb,hu,hs,(abs_le.mp ht).1,Nat.cast_nonneg (α:=ℝ) t]

theorem compara_log (hx : 0<x) (hy : x≤y) (hz : y≤3*x)
    (he : Real.log 3 ≤ δ*Real.log x) :
    Real.log x ≤ Real.log y ∧ Real.log y ≤ Real.log x+δ*Real.log x := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hx
  have h := Real.log_le_log (hp.trans_le (Nat.cast_le.mpr hy)) (Nat.cast_le.mpr hz)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne'] at h
  exact ⟨Real.log_le_log hp (Nat.cast_le.mpr hy),by linarith⟩

end
#print axioms al_unirse
#print axioms antes
#print axioms costo_reloj
#print axioms reloj_bajo
#print axioms compara_log
end Seleccion
