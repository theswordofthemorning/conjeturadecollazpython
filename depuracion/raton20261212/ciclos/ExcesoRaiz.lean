/- Cota explícita por encima de log en base alfa del período.
   Sólo se presupone la forma homogénea de Rhin. -/
import AbsorberRaiz
namespace Camaleonas
open Salidas Real
variable {S n x h t : ℕ}

noncomputable def escalaPeriodo (n : ℕ) := log n / log alfaGiro

theorem escala_positiva (hn : 0<n) : 0≤escalaPeriodo n :=
  div_nonneg (log_nonneg (by exact_mod_cast hn)) (log_nonneg (by linarith [banda_alfa.1]))

theorem comparar_escala (hn : 0<n) (hp : (n:ℝ)*(325/303:ℝ)^t≤alfaGiro^S) :
    7*escalaPeriodo n+t≤7*(S:ℝ) := by
  have ha := alfa_positiva
  have hl := log_pos (show 1<alfaGiro by linarith [banda_alfa.1])
  have hu := log_le_log (by positivity) hp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hu
  have hv := log_le_log ha (alfa_superior.trans (by norm_num : (8:ℝ)/5≤(325/303:ℝ)^7))
  rw [log_pow] at hv
  push_cast at hv
  have hw := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) t)
  unfold escalaPeriodo
  apply le_of_mul_le_mul_right _ hl
  rw [add_mul,mul_assoc (7:ℝ),div_mul_cancel₀ _ hl.ne']
  linarith only [hu,hw]

theorem escala_raiz (hn : 0<n) (ht : 4096≤t) (hu : S<2*(t+1)^2)
    (hp : (n:ℝ)*(13/12:ℝ)^t≤49*(S:ℝ)^2*alfaGiro^S) :
    escalaPeriodo n+√(escalaPeriodo n)/10≤S := by
  have he := comparar_escala hn (absorber_raiz ht hu hp)
  have ht' : (4096:ℝ)≤t := by exact_mod_cast ht
  have hu' : (S:ℝ)<2*((t:ℝ)+1)^2 := by exact_mod_cast hu
  have hq := sq_sqrt (escala_positiva hn)
  have hd : 49*escalaPeriodo n≤100*(t:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0≤(t:ℝ)-4096 by linarith) (Nat.cast_nonneg (α:=ℝ) t)]
  have hw : 7*√(escalaPeriodo n)≤10*(t:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) t]
  linarith

theorem raiz_presupuesto (hR : CotaRhin) (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤S) (hp : 33554432≤S) :
    escalaPeriodo n+√(escalaPeriodo n)/10≤S := by
  obtain ⟨h1,h2⟩ := intervalo_raiz S
  have ht : 4096≤Nat.sqrt (S/2) := by
    by_contra! he
    have hv := Nat.pow_le_pow_left (show Nat.sqrt (S/2)+1≤4096 by omega) 2
    omega
  exact escala_raiz (by have := hc.largo; omega) ht h2
    (plazo_raiz hR hc hh hu hs (by omega) h1)

theorem exceso_raiz (hR : CotaRhin) (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hl : 33554432≤escalaPeriodo n) :
    escalaPeriodo n+√(escalaPeriodo n)/10≤desacuerdos n x (iterar h x) := by
  by_cases hp : 33554432≤desacuerdos n x (iterar h x)
  · exact raiz_presupuesto hR hc hh hu le_rfl hp
  have he := raiz_presupuesto hR hc hh hu (Nat.le_of_not_ge hp) le_rfl
  push_cast at he
  have hs := Real.sqrt_pos.mpr (show 0<escalaPeriodo n by linarith)
  linarith

#check exceso_raiz
#print axioms comparar_escala
#print axioms raiz_presupuesto
#print axioms exceso_raiz
end Camaleonas
