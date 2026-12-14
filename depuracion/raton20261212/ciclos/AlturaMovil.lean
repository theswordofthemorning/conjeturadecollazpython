/- Media de los logaritmos de las h entradas de la ventana.
   Los márgenes h+1 cubren los dos extremos y el paso discrepante. -/
import PrecioParejas
namespace Camaleonas
open Salidas TresUnos Real Finset

noncomputable def bitsDe (x : ℕ) : ℝ := log x / log 2
noncomputable def alturaMovil (h x : ℕ) : ℝ :=
  1+h+(∑ i ∈ range h, bitsDe (iterar i x))/h

variable {x h n : ℕ}

theorem bits_cerca (hx : 0<x) (i : ℕ) :
    bitsDe (iterar i x) ≤ bitsDe x+i ∧ bitsDe x ≤ bitsDe (iterar i x)+i := by
  have h2 : 0<log 2 := log_pos (by norm_num)
  have un_paso (u : ℕ) (hu : 0<u) :
      bitsDe (T u) ≤ bitsDe u+1 ∧ bitsDe u ≤ bitsDe (T u)+1 := by
    have hv : 0<T u := PasoGiro.iterado_positivo hu 1
    have ha : (T u:ℝ) ≤ 2*u := by
      exact_mod_cast (show T u≤2*u by unfold T; split <;> omega)
    have hb : (u:ℝ) ≤ 2*T u := by
      exact_mod_cast (show u≤2*T u by unfold T; split <;> omega)
    have hc := log_le_log (by positivity) ha
    have hd := log_le_log (by positivity) hb
    rw [log_mul (by positivity) (by positivity)] at hc hd
    unfold bitsDe
    constructor <;> rw [div_le_iff₀ h2,add_mul,div_mul_cancel₀ _ h2.ne'] <;> linarith
  induction i generalizing x with
  | zero => simp [iterar]
  | succ i ih =>
    obtain ⟨ha,hb⟩ := un_paso x hx
    obtain ⟨hc,hd⟩ := ih (x:=T x) (PasoGiro.iterado_positivo hx 1)
    rw [iterar]
    push_cast
    constructor <;> linarith

theorem bits_en_ventana (hh : 0<h) (hx : 0<x) (t : ℕ) (ht : t≤h) :
    bitsDe (iterar t x)+1 ≤ alturaMovil h x := by
  have hp : 0<(h:ℝ) := by positivity
  have hi (i : ℕ) (hi : i ∈ range h) :
      bitsDe (iterar t x)-h ≤ bitsDe (iterar i x) := by
    have hj := mem_range.mp hi
    by_cases hv : i≤t
    · have hu := (bits_cerca (PasoGiro.iterado_positivo hx i) (t-i)).1
      rw [←sumar,Nat.add_sub_of_le hv] at hu
      have hd : ((t-i:ℕ):ℝ)≤h := by exact_mod_cast (show t-i≤h by omega)
      linarith
    have hu := (bits_cerca (PasoGiro.iterado_positivo hx t) (i-t)).2
    rw [←sumar,Nat.add_sub_of_le (by omega : t ≤ i)] at hu
    have hd : ((i-t:ℕ):ℝ)≤h := by exact_mod_cast (show i-t≤h by omega)
    linarith
  have he := sum_le_sum hi
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at he
  have hd := (le_div_iff₀ hp).mpr he
  unfold alturaMovil
  linarith

theorem altura_positiva (hh : 0<h) (hx : 0<x) : 0≤alturaMovil h x := by
  have hb : 0≤bitsDe x := div_nonneg (log_nonneg (by exact_mod_cast hx))
    (log_nonneg (by norm_num))
  have hi : bitsDe x+1 ≤ alturaMovil h x := bits_en_ventana hh hx 0 (Nat.zero_le _)
  linarith

theorem altura_desde_minimo (hh : 0<h) (hx : 0<x) {b : ℕ} (hb : iterar h x<2^b) :
    alturaMovil h x≤b+2*(h:ℝ)+1 := by
  have h2 : 0<log 2 := log_pos (by norm_num)
  have ht : bitsDe (iterar h x)<b := by
    rw [bitsDe,div_lt_iff₀ h2,←log_pow]
    exact log_lt_log (by exact_mod_cast PasoGiro.iterado_positivo hx h) (by exact_mod_cast hb)
  have hi (i : ℕ) (hi : i ∈ range h) : bitsDe (iterar i x) ≤ b+(h:ℝ) := by
    have hj := mem_range.mp hi
    have hu := (bits_cerca (PasoGiro.iterado_positivo hx i) (h-i)).2
    rw [←sumar,Nat.add_sub_of_le hj.le] at hu
    have hd : ((h-i:ℕ):ℝ)≤h := by exact_mod_cast Nat.sub_le h i
    linarith
  have he := sum_le_sum hi
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (h:ℝ)] at he
  have hd := (div_le_iff₀ (by positivity : (0:ℝ)<h)).mpr he
  unfold alturaMovil
  linarith

theorem plazo_movil (hh : 0<h) (hx : 0<x) (hd : x≠iterar h x)
    (hc : desacuerdos n x (iterar h x)=0) : (n:ℝ)+1≤alturaMovil h x := by
  have hb : 2^n≤x ∨ 2^n ≤ iterar h x := by
    by_contra! hu
    exact hd (igualdad_inicial hu.1 hu.2 hc)
  have hl (i : ℕ) (hi : i≤h) (he : 2^n ≤ iterar i x) : (n:ℝ)+1≤alturaMovil h x := by
    apply le_trans _ (bits_en_ventana hh hx i hi)
    have ht : (n:ℝ)≤bitsDe (iterar i x) := by
      rw [bitsDe,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),←log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast he)
    linarith
  rcases hb with hv|hv
  · exact hl 0 (Nat.zero_le _) hv
  exact hl h le_rfl hv

theorem cambio_altura (h x : ℕ) :
    alturaMovil h (T x)-alturaMovil h x=(bitsDe (iterar h x)-bitsDe x)/h := by
  have he := sum_range_succ' (fun i => bitsDe (iterar i x)) h
  rw [sum_range_succ] at he
  simp only [iterar] at he
  unfold alturaMovil
  rw [add_sub_add_left_eq_sub,←sub_div]
  congr 1
  linarith

#print axioms bits_en_ventana
#print axioms altura_desde_minimo
#print axioms plazo_movil
#print axioms cambio_altura
end Camaleonas
