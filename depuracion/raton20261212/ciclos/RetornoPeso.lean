/- Si el peso supera los desacuerdos que quedan, todas las ventanas
   posteriores tienen peso positivo. Su altura se puede acotar desde
   el final, sin invertir el mapa T. -/
import TramosPeso
namespace Camaleonas
open Salidas TresUnos Real Finset

variable {P h x n r : ℕ}

theorem descenso_limitado (hh : 0<h) (hp : PisoVentana x)
    (hs : r+(h-48)<peso h x) :
    ((min 32 (r+1):ℕ):ℝ) ≤ 32*(alturaMovil h (T x)-alturaMovil h x+1) := by
  have he := log_recorrido hp.positivo h
  unfold brechaCiclo at he
  have h0 := sum_nonneg (s:=range h) fun i _ => (signo_error (PasoGiro.iterado_positivo hp.positivo i)).1
  obtain ⟨_,hu,hl,_⟩ := bandas_log
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have h3 := log_pos (by norm_num : (1:ℝ)<3)
  have hprop : (r+1)*h ≤ (peso h x)*48 := by
    have hq := PasoGiro.longitud_peso h x
    by_cases ht : h≤48
    · exact Nat.mul_le_mul (by omega) ht
    have he' : (r+1)*(h-48)≤48*(h-48) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_sub] at he'
    omega
  have ha : ((min 32 (r+1):ℕ):ℝ)*(h:ℝ)*log 2 ≤ 32*(peso h x)*log 3 := by
    have heq : ((min 32 (r+1):ℕ):ℝ)*h ≤ (peso h x:ℝ)*48 := by
      exact_mod_cast (Nat.mul_le_mul_right h (min_le_right 32 (r+1))).trans hprop
    have hq := mul_le_mul_of_nonneg_right heq h2.le
    have hw := mul_le_mul_of_nonneg_left (show 48*log 2≤32*log 3 by linarith) (Nat.cast_nonneg (peso h x))
    linarith
  rw [cambio_altura,bitsDe,bitsDe,←sub_div]
  have hg : ((min 32 (r+1):ℕ):ℝ)/32-1 ≤
      (log (iterar h x)-log x)/log 2/h := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<h),le_div_iff₀ h2]
    linarith
  linarith

theorem descenso_tramo (hh : 0<h) (hp : PisoVentana x)
    (hd : x≠iterar h x) (hs : r+(h-48)<peso h x)
    (hz : desacuerdos n x (iterar h x)=0) (j : ℕ) (hj : j≤n+1) :
    ((min 32 (r+1):ℕ):ℝ)*alturaMovil h x ≤ 32*alturaMovil h (iterar j x) := by
  let z := ((min 32 (r+1):ℕ):ℝ)
  have he : z≤32 := by unfold z; exact_mod_cast min_le_left 32 (r+1)
  have hl : (j:ℝ)≤alturaMovil h x := by
    have : (j:ℝ)≤n+1 := by exact_mod_cast hj
    exact this.trans (plazo_movil hh hp.positivo hd hz)
  have hu : (j:ℝ)*z≤32*(alturaMovil h (iterar j x)-alturaMovil h x+j) := by
    clear hl
    induction j with
    | zero => simp [iterar]
    | succ j ih =>
      have hw := desacuerdos_suma j (n-j) x (iterar h x)
      rw [Nat.add_sub_of_le (by omega : j≤n),hz] at hw
      have ht' := peso_trasladado h j x
      have hq : r+(h-48)<peso h (iterar j x) := by unfold desacuerdos at hw; omega
      have hv : z≤32*(alturaMovil h (T (iterar j x))-alturaMovil h (iterar j x)+1) :=
        descenso_limitado hh (hp.avanzar j) hq
      rw [sumar j 1,show iterar 1 (iterar j x)=T (iterar j x) by rfl]
      push_cast
      linarith [ih (by omega)]
  change z*alturaMovil h x≤_
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he)]

def cotaRetroceso : ℕ → ℕ
  | 0 => 1
  | k+1 => (32*cotaRetroceso k+(min 32 (k+1)-1))/min 32 (k+1)

theorem cota_retroceso (r : ℕ) :
    32*cotaRetroceso r≤min 32 (r+1)*cotaRetroceso (r+1) := by
  let b := min 32 (r+1)
  have hb : 0<b := by unfold b; omega
  let a := 32*cotaRetroceso r
  have he := Nat.mod_add_div (a+(b-1)) b
  have hl := Nat.mod_lt (a+(b-1)) hb
  rw [cotaRetroceso]
  change a≤b*((a+(b-1))/b)
  omega

theorem retroceso_mono (r : ℕ) : cotaRetroceso r≤cotaRetroceso (r+1) := by
  have he := cota_retroceso r
  have hd := Nat.mul_le_mul_right (cotaRetroceso (r+1)) (min_le_left 32 (r+1))
  omega

theorem aplicar_retroceso {A B C : ℝ} (hc : 0≤C)
    (ht : ((min 32 (r+1):ℕ):ℝ)*A≤32*B) (hb : B≤cotaRetroceso r*C) :
    A≤cotaRetroceso (r+1)*C := by
  have hv : 32*(cotaRetroceso r:ℝ)≤((min 32 (r+1):ℕ):ℝ)*cotaRetroceso (r+1) := by
    exact_mod_cast cota_retroceso r
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<((min 32 (r+1):ℕ):ℝ) by
    exact_mod_cast (show 0<min 32 (r+1) by omega))
  linarith [mul_le_mul_of_nonneg_right hv hc]

#print axioms descenso_tramo
#print axioms cota_retroceso
end Camaleonas
