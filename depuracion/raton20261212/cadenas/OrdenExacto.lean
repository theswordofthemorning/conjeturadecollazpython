/- Cada factor entero a ≥ 2 se obtiene si ninguno de los primeros
   a−1 múltiplos del giro es nulo. Las dos premisas se escriben en el tipo. -/
import EscalasMoviles
namespace Camaleonas.Movil
open Salidas CadenaDeCortes Real
variable {n x h s a K : ℕ}

def constante (a K : ℕ) := 60+4*a+3*(15+margen 1 (3*a^2) K)

theorem orden (he : Estimacion (3*a^2) (8*(3*a^2)) K)
    (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s)
    (ha : 2≤a) (ho : ∀ t, 0<t → t<a → ¬ n ∣ t*h) :
    (n:ℝ)≤(constante a K:ℝ)*s^2*alfaGiro^(s/a) := by
  have hz : 0<a := by omega
  have hα : 0<alfaGiro := by linarith [banda_alfa.1]
  rcases disyuncion he (by positivity) hR hc hh hu hs hp ha ho with hl|hl
  · have hi := escala_radio (log_por_distancia hR hc hh hu hs hp) hp ha hl
    apply hi.trans
    have hb : (60+4*(a:ℝ))≤(constante a K:ℝ) := by
      exact_mod_cast Nat.le_add_right (60+4*a) (3*(15+margen 1 (3*a^2) K))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
      (sq_nonneg _)) (by positivity)
  · have hi := escala_grupos hp ha rfl hl
    apply hi.trans
    have hb : 3*(15+(margen 1 (3*a^2) K:ℝ))≤(constante a K:ℝ) := by
      exact_mod_cast Nat.le_add_left (3*(15+margen 1 (3*a^2) K)) (60+4*a)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
      (sq_nonneg _)) (by positivity)

theorem doble (he : Estimacion 12 96 K) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) :
    (n:ℝ)≤(constante 2 K:ℝ)*s^2*alfaGiro^(s/2) := by
  apply orden (a:=2) he hR hc hh hu hs hp (by decide)
  intro t ht ht'
  rw [show t=1 by omega,one_mul]
  exact Nat.not_dvd_of_pos_of_lt hh hu

theorem triple (he : Estimacion 27 216 K) (hR : CotaRhin) (hc : CicloPropio n x)
    (hh : 0<h) (hu : h<n) (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s)
    (hn : 2*h≠n) :
    (n:ℝ)≤(constante 3 K:ℝ)*s^2*alfaGiro^(s/3) := by
  apply orden (a:=3) he hR hc hh hu hs hp (by decide)
  rintro t ht ht' ⟨k,hk⟩
  rcases (show t=1 ∨ t=2 by omega) with rfl|rfl
  · have := Nat.le_of_dvd hh (show n∣h from ⟨k,by omega⟩)
    omega
  have hk' : 2≤k := by
    by_contra! he'
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp at hk <;> omega
  have := Nat.mul_le_mul_left n hk'
  omega

#check orden
#check doble
#check triple
#print axioms orden
#print axioms doble
#print axioms triple
end Camaleonas.Movil
