/- Se distingue cada familia para conservar la tasa de −17 cuando
   escasean las copias de −1 y de −5. -/
import DuracionCopia
namespace Camaleonas
open Salidas TresUnos CambiosFantasma Real
open PuenteFases (referencia)
variable {l g x : ℕ}

noncomputable def tasaCopia (g : ℕ) : ℝ :=
  if g=1 then alfaCopia else if g≤10 then 2*alfaCopia/3 else 7*alfaCopia/11

noncomputable def productoCopia : List Tramo → ℝ
  | [] => 1
  | c::cs => tasaCopia c.g*productoCopia cs

theorem tasa_minima (g : ℕ) : 1+1/120≤tasaCopia g := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hl : (1331:ℝ)/840≤alfaCopia := by
    obtain ⟨_,ha,hb,_⟩ := bandas_log
    unfold alfaCopia
    rw [le_div_iff₀ h2]
    linarith
  unfold tasaCopia
  split_ifs <;> linarith

set_option maxHeartbeats 1000000 in
theorem tabla_once : ∀ v ∈ fases, 10<v →
    referencia 11 v=v ∧ PuenteFases.peso 11 v=7 ∧
    ∀ j : Fin 11, 11*PuenteFases.peso j.val v≤7*j.val+21 := by
  decide +kernel

theorem peso_once (hg : g∈fases) (hf : 10<g) (hs : Sigue l x g) :
    11*peso l x≤7*l+21 := by
  rw [igual hs]
  clear hs
  obtain ⟨hr,he,hb⟩ := tabla_once g hg hf
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases h : l<11
    · exact hb ⟨l,h⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    subst l
    have hi := ih k (by omega)
    rw [vuelta,hr,he]
    omega

theorem altura_tasa (hx : 0<x) (hg : g∈fases) (hs : Sigue l x g) :
    bitsCopia (iterar l x)≤tasaCopia g*bitsCopia x+5 := by
  by_cases hf : g≤10
  · unfold tasaCopia
    rw [if_pos hf]
    split
    · linarith [crece_copia hx hg hs]
    next he => linarith [avance_no_uno hx hg he hs]
  rw [show (5:ℝ)=1+4 by norm_num]
  apply avance_tasa hx hg hs (by linarith [tasa_minima g]) (by norm_num)
  rw [tasaCopia,if_neg (by omega),if_neg hf]
  have hp := mul_le_mul_of_nonneg_left
    (show 11*(peso l x:ℝ)≤7*l+21 by exact_mod_cast peso_once hg (by omega) hs)
    (show 0≤alfaCopia by linarith [banda_copia.1])
  linarith only [hp,banda_copia.2]

#print axioms peso_once
#print axioms tasa_minima
#print axioms altura_tasa
end Camaleonas
