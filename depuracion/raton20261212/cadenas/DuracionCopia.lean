/- Longitud de una cadena finita, sin condición sobre su punto de llegada. -/
import ParejaCopia
namespace Camaleonas
open Salidas TresUnos CambiosFantasma Real

theorem base_no_neg (x : ℕ) : 0≤baseCopia x := by
  unfold baseCopia
  linarith [copia_no_neg x]

theorem prolongar_copia {A B L W V : ℝ} (ha : 0≤A) (hv : 1≤V)
    (hl : L≤3*A) (hb : B≤razonCopia*A) (hw : W+6*B≤7*V*B) :
    L+W+6*A≤7*(V*razonCopia)*A := by
  have hh := mul_le_mul_of_nonneg_right razon_minima ha
  have ht := mul_le_mul_of_nonneg_left hb (show 0≤7*V-6 by linarith)
  linarith only [hh,ht,hl,hw]

theorem duracion_copia {x : ℕ} {cs : List Tramo} (hx : 0<x) (hv : Valida cs)
    (hi : Imitacion x cs) :
    (pasos cs:ℝ)+6*baseCopia x≤7*razonCopia^(cs.length/2)*baseCopia x := by
  have he := base_no_neg x
  match cs with
  | [] =>
    simp only [pasos,List.length_nil,Nat.zero_div,pow_zero,Nat.cast_zero]
    linarith
  | [c] =>
    obtain ⟨hs,_⟩ := hi
    have hg := (hv c (by simp)).2
    have hl := plazo_copia hx hg hs
    simp only [pasos,List.length_cons,List.length_nil,Nat.add_zero,show 1/2=(0:ℕ) by decide,pow_zero]
    unfold baseCopia
    linarith
  | a::b::cs =>
    obtain ⟨ha,h1⟩ := hi
    obtain ⟨hb,h2⟩ := h1
    have h3 := (hv a (by simp)).2
    have h4 := (hv b (by simp)).2
    obtain ⟨hl,hs⟩ := pareja_copia hx h3 h4 ha hb
    have hw := duracion_copia (CambiosFantasma.positivo (CambiosFantasma.positivo hx a.l) b.l)
      (cs:=cs) (fun c hc => hv c (by simp [hc])) h2
    have hu := prolongar_copia he (one_le_pow₀ (by linarith [razon_minima])) hl hs hw
    rw [pasos,pasos,List.length_cons,List.length_cons,
        show (cs.length+1+1)/2=cs.length/2+1 by omega,pow_succ]
    push_cast
    rwa [←add_assoc]
termination_by cs.length

theorem longitud_cadenas {x j m : ℕ} {cs : List Tramo} (hx : 0<x) (hv : Valida cs)
    (hi : Imitacion x cs) (hj : pasos cs=j) (hm : cs.length≤m) :
    (j:ℝ) ≤ (7*razonCopia^(m/2)-6)*(log (x+136:ℝ)/log 2+14) := by
  have he := duracion_copia hx hv hi
  rw [hj] at he
  have hu := pow_le_pow_right₀ (show 1≤razonCopia by linarith [razon_minima])
    (show cs.length/2≤m/2 from Nat.div_le_div_right hm)
  have ht := mul_le_mul_of_nonneg_right hu (base_no_neg x)
  change (j:ℝ) ≤ (7*razonCopia^(m/2)-6)*baseCopia x
  linarith only [he,ht]

#check longitud_cadenas
#print axioms duracion_copia
#print axioms longitud_cadenas
end Camaleonas
