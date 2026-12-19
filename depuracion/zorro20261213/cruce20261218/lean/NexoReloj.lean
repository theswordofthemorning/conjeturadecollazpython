import TechoLargo
import AterrizajeMovil

/-!
  Un nexo puede tener dos fechas distintas. La traslación del reloj
  después del encuentro cuesta a lo sumo dos veces el plazo en T.
-/
namespace Longitud
open Finset Fuse Fuse.Linear Fuse.Couple TresPistas
open Salidas Reinicios
open scoped Classical
noncomputable section
variable {p q : Pt} {x P : ℝ} {n j a b w r k N m t : ℕ}
variable {C i d u z : ℕ} {U V F : ℕ → Prop}
open Auditoria Auditoria.Arbol Filter Topology
open CollatzLocal CollatzLocal.Descent CollatzLocal.Narrow.TailDensity
open CollatzLocal.Power
local notation "ℓ" => Ritmo.rango
variable {L M : ℕ} {ρ ε π : ℝ}
variable {y s H : ℕ} {δ : ℝ}
local notation "clk" => CollatzLocal.Power.clock

def Corta (C : ℕ) (δ : ℝ) := 0<δ ∧ δ≤1/4 ∧ 1≤C ∧ 8≤δ*C*Real.log 2

theorem Corta.paga (h : Corta C δ) (hu : 2^(C*d)≤u) :
    8*(d:ℝ) ≤ δ*Real.log u := by
  have ht := Real.log_le_log (by positivity : (0:ℝ)<((2:ℕ)^(C*d):ℕ))
    (Nat.cast_le (α:=ℝ) |>.mpr hu)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul] at ht
  linarith only [mul_le_mul_of_nonneg_right h.2.2.2 (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left ht h.1.le]

theorem coordenada (hu : 2^(C*d)≤u) (hz : 2^(C*d)≤z) (h : u≤2^d*z) :
    Real.log u ≤ Real.log z+d := by
  have hp := lt_of_lt_of_le (by positivity : 0<2^(C*d)) hz
  have hv := lt_of_lt_of_le (by positivity : 0<2^(C*d)) hu
  have hl := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hv) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) d),Nat.cast_nonneg (α:=ℝ) d]

theorem Corta.traduce (h : Corta C δ) (hu : 2^(C*d)≤u) (hz : 2^(C*d)≤z)
    (h1 : u≤2^d*z) (h2 : z≤2^d*u) (hi : i ≤ s+2*d) (hs : s ≤ i+2*d)
    (P : ℝ) (he : |P+speed*i-Real.log u| ≤ δ*Real.log u) :
    |P+speed*s-Real.log z| ≤ 4*δ*Real.log z := by
  have hp := h.paga hz
  have hm : δ*Real.log u ≤ 2*δ*Real.log z := by
    have hc := coordenada hu hz h1
    have hl : Real.log u ≤ 2*Real.log z := by
      linarith only [hc,hp,mul_le_mul_of_nonneg_right h.2.1 (Real.log_natCast_nonneg z),
        Nat.cast_nonneg (α:=ℝ) d]
    linarith only [mul_le_mul_of_nonneg_left hl h.1.le]
  have hc : speed*d ≤ (d:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) d)
    (by linarith only [speed_bounds.2])
  have hv := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) Lector.positiva.le
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) Lector.positiva.le
  push_cast at hv ht
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2,coordenada hu hz h1,coordenada hz hu h2,
    hv,ht,hc,hp,hm,Nat.cast_nonneg (α:=ℝ) d]

theorem cuenta_reloj (u : ℕ) (hj : j≤d) : clk u j ≤ 2*d := by
  unfold CollatzLocal.Power.clock
  have := CollatzLocal.Slide.count_le u j
  omega

theorem igual_reloj (e : iterar j u=iterar k z) (s : ℕ) :
    collatz^[s+clk u j] u=collatz^[s+clk z k] z := by
  rw [Function.iterate_add_apply,Function.iterate_add_apply,ordinary,ordinary,
    RelojesLibres.recorrido,RelojesLibres.recorrido,e]

end
#print axioms Corta.paga
#print axioms coordenada
#print axioms Corta.traduce
#print axioms cuenta_reloj
#print axioms igual_reloj
end Longitud
