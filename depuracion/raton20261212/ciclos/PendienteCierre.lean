/- Para d≤26, por cada ventana con p impares se recuperan al menos
   p/17 bits respecto de una caída de un bit. -/
import NoventaCuatro
namespace Camaleonas
open Salidas TresUnos Real Finset

variable {h x n p : ℕ}

theorem pendiente_cierre (hh : 0<h) (ht : h≤26) (hp : PisoVentana x)
    (hs : p≤peso h x) :
    (p:ℝ) ≤ 17*(alturaMovil h (T x)-alturaMovil h x+1) := by
  have he := log_recorrido hp.positivo h
  unfold brechaCiclo at he
  have h0 := sum_nonneg (s:=range h) fun i _ => (signo_error (PasoGiro.iterado_positivo hp.positivo i)).1
  obtain ⟨_,hu,hl,_⟩ := bandas_log
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have ha : (p:ℝ)*h*log 2 ≤ 17*peso h x*log 3 := by
    have heq : (p:ℝ)*h ≤ (peso h x:ℝ)*26 := by exact_mod_cast Nat.mul_le_mul hs ht
    have hq := mul_le_mul_of_nonneg_right heq h2.le
    have hw := mul_le_mul_of_nonneg_left (show 26*log 2≤17*log 3 by linarith) (Nat.cast_nonneg (peso h x))
    linarith
  rw [cambio_altura,bitsDe,bitsDe,←sub_div]
  have hg : (p:ℝ)/17-1 ≤ (log (iterar h x)-log x)/log 2/h := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<h),le_div_iff₀ h2]
    linarith
  linarith

theorem tramo_cierre (hh : 0<h) (ht : h≤26) (hp : PisoVentana x)
    (hd : x≠iterar h x) (hs : p≤peso h x) (hm : p≤17)
    (hz : desacuerdos n x (iterar h x)=0) (j : ℕ) (hj : j≤n+1) :
    (p:ℝ)*alturaMovil h x ≤ 17*alturaMovil h (iterar j x) := by
  have hl : (j:ℝ)≤alturaMovil h x := by
    have : (j:ℝ)≤n+1 := by exact_mod_cast hj
    exact this.trans (plazo_movil hh hp.positivo hd hz)
  have hu : (j:ℝ)*p≤17*(alturaMovil h (iterar j x)-alturaMovil h x+j) := by
    clear hl
    induction j with
    | zero => simp [iterar]
    | succ j ih =>
      have hw := desacuerdos_suma j (n-j) x (iterar h x)
      rw [Nat.add_sub_of_le (by omega : j≤n),hz] at hw
      have ht' := peso_trasladado h j x
      have hq : p≤peso h (iterar j x) := by unfold desacuerdos at hw; omega
      have hv := pendiente_cierre hh ht (hp.avanzar j) hq
      rw [sumar j 1,show iterar 1 (iterar j x)=T (iterar j x) by rfl]
      push_cast
      linarith [ih (by omega)]
  have he : (p:ℝ)≤17 := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he)]

/- El índice k cumple k+t=r+16, donde t es el peso de llegada y r
   el saldo. La diferencia r−t puede tomar valores negativos. -/
def pisoCierre (k : ℕ) := min 17 (max (k+1-16) (16-k))

def costeCierre : ℕ → ℕ
  | 0 => 1
  | k+1 => (17*costeCierre k+(pisoCierre k-1))/pisoCierre k

theorem piso_cierre (k : ℕ) : 0<pisoCierre k ∧ pisoCierre k≤17 := by
  unfold pisoCierre
  omega

theorem coste_cierre (k : ℕ) :
    17*costeCierre k≤pisoCierre k*costeCierre (k+1) := by
  let a := 17*costeCierre k
  let b := pisoCierre k
  have hb : 0<b := (piso_cierre k).1
  have he := Nat.mod_add_div (a+(b-1)) b
  have hl := Nat.mod_lt (a+(b-1)) hb
  rw [costeCierre]
  change a≤b*((a+(b-1))/b)
  omega

theorem cierre_mono : Monotone costeCierre := by
  apply monotone_nat_of_le_succ
  intro k
  have he := coste_cierre k
  have hd := Nat.mul_le_mul_right (costeCierre (k+1)) (piso_cierre k).2
  omega

theorem aplicar_cierre {A B C : ℝ} {k : ℕ} (hc : 0≤C)
    (ht : (pisoCierre k:ℝ)*A≤17*B) (hb : B≤costeCierre k*C) :
    A≤costeCierre (k+1)*C := by
  have hv : 17*(costeCierre k:ℝ)≤(pisoCierre k:ℝ)*costeCierre (k+1) := by
    exact_mod_cast coste_cierre k
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(pisoCierre k:ℝ) by exact_mod_cast (piso_cierre k).1)
  linarith [mul_le_mul_of_nonneg_right hv hc]

#print axioms tramo_cierre
#print axioms cierre_mono
end Camaleonas
