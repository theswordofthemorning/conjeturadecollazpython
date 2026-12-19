import PorEncima
import Subfamilias

/-!
  Debajo del tiempo crítico la lista visible queda vacía con densidad uno
  si la altura de las rutas del socio no consume el margen. Se usa el
  límite entero uniforme 4^j por el tamaño inicial.
-/
namespace Lector
open Finset Filter Topology CollatzLocal CollatzLocal.Power
open Raices IgualdadIdentitaria

def Inferior (a b d : ℕ → ℕ) := ∃ ε : ℝ, 0 < ε ∧
  ∀ᶠ x : ℕ in atTop, speed * a x + (20 + (d x : ℝ) + 2*b x) * Real.log 2 ≤
    (1-ε) * Real.log x

theorem corta {m d : ℕ} (hm : m ∈ Letras.candidatos d) : m < 2^(20+d) := by
  rw [Letras.candidatos,mem_insert] at hm
  rcases hm with e|h
  · subst m
    exact one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega)
  · refine (mem_range.mp (Letras.dentro _ h)).trans_le ?_
    rw [Letras.moduloTotal,pow_add]
    exact Nat.mul_le_mul_right _ (by decide)

theorem altura {m d : ℕ} (hm : m ∈ Letras.candidatos d) (hp : 0<m) (j : ℕ) :
    collatz^[j] m < 2^(20+d+2*j) := by
  induction j with
  | zero => simpa using corta hm
  | succ j ih =>
    rw [Function.iterate_succ_apply',Nat.mul_succ,←Nat.add_assoc,pow_add _ _ 2]
    have := positivo_c hp j
    change (if collatz^[j] m % 2 = 0 then collatz^[j] m / 2 else 3 * collatz^[j] m + 1) < _
    split <;> omega

theorem separa {x a b d : ℕ} {R : ℝ} {N : ℕ}
    (hm : speed * a + (20+(d:ℝ)+2*b) * Real.log 2 < Real.log x - R)
    (h : Lands x N R) : leer x a b d = 0 := by
  obtain ⟨t,_,ht,hf⟩ := h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : 0 ≤ (20+(d:ℝ)+2*b) * Real.log 2 := by positivity
  have at' : a ≤ t := by
    have u : speed * a ≤ speed * t := by linarith only [hm,(abs_le.mp ht).1,hu]
    exact_mod_cast le_of_mul_le_mul_left u positiva
  rw [vacio]
  rintro ⟨m,hmem⟩
  obtain ⟨hc,hp,i,hi,j,hj,e⟩ := lectura.mp hmem
  have hlt := (altura hc hp j).trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : 20+d+2*j ≤ 20+d+2*b))
  have hli := hf i (hi.trans at')
  rw [← e] at hlt
  have hlog := Real.log_lt_log (by exact_mod_cast hli.1 : 0<(collatz^[i] x:ℝ))
    (Nat.cast_lt (α:=ℝ) |>.mpr hlt)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hlog
  push_cast at hlog
  have hu' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi : (i:ℝ) ≤ a) positiva.le
  linarith only [hlog, (abs_le.mp hli.2).1, hm,hu']

theorem temprano {a b d : ℕ → ℕ} (ha : Inferior a b d) :
    Tendsto (proportion fun x => leer x (a x) (b x) (d x) = 0) atTop (𝓝 1) := by
  obtain ⟨ε,hε,he⟩ := ha
  refine by_landing ?_
  filter_upwards [radius_small (half_pos hε)] with j hj
  filter_upwards [hj,he,crece.eventually (eventually_gt_atTop 0)] with x hr he ht
  intro h
  refine separa ?_ h
  change 0 < Real.log x at ht
  linarith only [hr,he,mul_pos hε ht]

#print axioms corta
#print axioms altura
#print axioms separa
#print axioms temprano
end Lector
