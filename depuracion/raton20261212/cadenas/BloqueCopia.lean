/- Coste binario de una imitación desde una de las quince fases.
   No se pide que haya descenso, llegada a 1 ni cierre de la órbita. -/
import CuentaCamaleonas
import BandasLog
namespace Camaleonas
open Salidas TresUnos CambiosFantasma Real
open PuenteFases (referencia)

noncomputable def alfaCopia : ℝ := log 3 / log 2
noncomputable def bitsCopia (x : ℕ) : ℝ := log (x+136:ℝ)/log 2
variable {x l g : ℕ}

theorem banda_copia : 3/2≤alfaCopia ∧ alfaCopia≤8/5 := by
  obtain ⟨hi,hs,hu,hv⟩ := bandas_log
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  unfold alfaCopia
  rw [le_div_iff₀ h2,div_le_iff₀ h2]
  constructor <;> linarith

theorem copia_no_neg (x : ℕ) : 0≤bitsCopia x :=
  div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) x])) (log_nonneg (by norm_num))

theorem limite_fase (hg : g∈fases) : g≤136 := by
  have ht : ∀ v ∈ fases, v≤136 := by decide +kernel
  exact ht g hg

theorem plazo_copia (hx : 0<x) (hg : g∈fases) (hs : Sigue l x g) :
    (l:ℝ)≤bitsCopia x := by
  have he : 2^l ∣ 3^peso l x*(x+g) := ⟨_,bloque hs⟩
  have hn : Nat.Coprime (2^l) (3^peso l x) :=
    (Nat.Coprime.pow_left _ (show Nat.Coprime 2 3 by decide)).pow_right _
  have hd := Nat.le_of_dvd (by omega : 0<x+g) (hn.dvd_of_dvd_mul_left he)
  have hu : (2:ℝ)^l≤x+136 := by exact_mod_cast (show 2^l≤x+136 by have := limite_fase hg; omega)
  unfold bitsCopia
  rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),←log_pow]
  exact log_le_log (by positivity) hu

set_option maxHeartbeats 1500000 in
theorem tabla_no_uno : ∀ v ∈ fases, v≠1 →
    0<periodo v ∧ referencia (periodo v) v=v ∧
    3*PuenteFases.peso (periodo v) v≤2*periodo v ∧
    ∀ j : Fin (periodo v), 3*PuenteFases.peso j.val v≤2*j.val+5 := by
  decide +kernel

theorem peso_no_uno (hg : g∈fases) (hf : g≠1) (hs : Sigue l x g) :
    3*peso l x≤2*l+5 := by
  rw [igual hs]
  clear hs
  obtain ⟨hp,hr,he,hb⟩ := tabla_no_uno g hg hf
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases h : l<periodo g
    · exact hb ⟨l,h⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    subst l
    have hi := ih k (by omega)
    rw [vuelta,hr]
    omega

#print axioms plazo_copia
#print axioms tabla_no_uno
#print axioms peso_no_uno
end Camaleonas
