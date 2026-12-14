/- Se usa log₂(x+136) en todas las fases. El cambio de referencia
   entre dos tramos queda cubierto por el mismo margen. -/
import BloqueCopia
namespace Camaleonas
open Salidas TresUnos CambiosFantasma Real

variable {x l g : ℕ}

theorem avance_copia (x l : ℕ) :
    bitsCopia (iterar l x) ≤ bitsCopia x+(alfaCopia-1)*l := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have paso (z : ℕ) : bitsCopia (T z)≤bitsCopia z+alfaCopia-1 := by
    have he : (2:ℝ)*(T z+136)≤3*(z+136) := by
      exact_mod_cast (show 2*(T z+136)≤3*(z+136) by unfold T; split <;> omega)
    have ht := log_le_log (by positivity) he
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at ht
    unfold bitsCopia alfaCopia
    rw [div_le_iff₀ h2,sub_mul,add_mul,div_mul_cancel₀ _ h2.ne',div_mul_cancel₀ _ h2.ne']
    linarith
  induction l generalizing x with
  | zero => simp [iterar]
  | succ l ih =>
    rw [iterar,Nat.cast_succ]
    linarith [ih (T x),paso x]

theorem crece_copia (hx : 0<x) (hg : g∈fases) (hs : Sigue l x g) :
    bitsCopia (iterar l x)≤alfaCopia*bitsCopia x := by
  have hu := mul_le_mul_of_nonneg_left (plazo_copia hx hg hs)
    (show 0≤alfaCopia-1 by linarith [banda_copia.1])
  linarith [avance_copia x l]

theorem avance_tasa (hx : 0<x) (hg : g∈fases) (hs : Sigue l x g)
    {a b : ℝ} (ha : 1≤a) (hb : 0≤b) (hq : alfaCopia*peso l x≤a*l+b) :
    bitsCopia (iterar l x)≤a*bitsCopia x+(1+b) := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hy : 2^l*iterar l x ≤ 3^peso l x*(x+136) := by
    have ha := Nat.mul_le_mul_left (2^l) (Nat.le_add_right (iterar l x) (PuenteFases.referencia l g))
    rw [←bloque hs] at ha
    exact ha.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (limite_fase hg) x))
  have hl := mul_le_mul_of_nonneg_left (plazo_copia hx hg hs)
    (show 0≤a-1 by linarith [ha])
  by_cases hm : iterar l x≤136
  · have he : (iterar l x:ℝ)+136≤2*(x+136) := by
      exact_mod_cast (show iterar l x+136≤2*(x+136) by omega)
    have ht := log_le_log (by positivity) he
    rw [log_mul (by positivity) (by positivity)] at ht
    have hv : bitsCopia (iterar l x)≤1+bitsCopia x := by
      unfold bitsCopia
      rw [div_le_iff₀ h2,add_mul,div_mul_cancel₀ _ h2.ne']
      linarith
    linarith [Nat.cast_nonneg (α:=ℝ) l,ha,
      mul_nonneg (show 0≤a-1 by linarith [ha]) (Nat.cast_nonneg (α:=ℝ) l)]
  have he : (2:ℝ)^l*(iterar l x+136)≤2*(3:ℝ)^(peso l x)*(x+136) := by
    have ht := Nat.mul_le_mul_left (2^l) (show iterar l x+136≤2*iterar l x by omega)
    rw [Nat.mul_left_comm] at ht
    have hd := ht.trans (Nat.mul_le_mul_left 2 hy)
    rw [←mul_assoc] at hd
    exact_mod_cast hd
  have ht := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at ht
  have hv : bitsCopia (iterar l x)≤bitsCopia x+1+alfaCopia*peso l x-l := by
    unfold bitsCopia alfaCopia
    rw [div_le_iff₀ h2,sub_mul,add_mul,add_mul,div_mul_cancel₀ _ h2.ne',
      mul_right_comm (log 3 / log 2),div_mul_cancel₀ _ h2.ne']
    linarith
  linarith only [hv,hq,hl]

theorem avance_no_uno (hx : 0<x) (hg : g∈fases) (hf : g≠1) (hs : Sigue l x g) :
    bitsCopia (iterar l x) ≤ (2*alfaCopia/3)*bitsCopia x+4 := by
  rw [show (4:ℝ)=1+3 by norm_num]
  apply avance_tasa hx hg hs (by linarith [banda_copia.1]) (by norm_num)
  have hp := mul_le_mul_of_nonneg_left
    (show 3*(peso l x:ℝ)≤2*l+5 by exact_mod_cast peso_no_uno hg hf hs)
    (show 0≤alfaCopia by linarith [banda_copia.1])
  linarith only [hp,banda_copia.2]

#print axioms crece_copia
#print axioms avance_no_uno
end Camaleonas
