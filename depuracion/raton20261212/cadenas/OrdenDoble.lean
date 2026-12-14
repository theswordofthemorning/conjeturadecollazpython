/- Un solo plazo para todos los órdenes desde a.
   Para a fijo el coeficiente no depende del ciclo, del giro ni de S. -/
import EscalaDoble
namespace Camaleonas.Doble
open Salidas Real CadenaDeCortes
variable {n h a x s K J : ℕ}

def constante (a K J : ℕ) := max (coste a K) (otroCoste a J)

theorem orden (he : Estimacion 3 60000 K)
    (hf : Estimacion (3*(2*a)^2) (8*(3*(2*a)^2)) J)
    (hR : CotaRhin) (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) (ha : 2≤a)
    (ho : ∀ u, 0<u → u<a → ¬ n∣u*h) :
    (n:ℝ)≤(constante a K J:ℝ)*s*(7/5:ℝ)^(s/a) := by
  have aux (m : ℕ) (hm : m≤constante a K J) :
      (m:ℝ)*s*(7/5:ℝ)^(s/a) ≤ (constante a K J:ℝ)*s*(7/5:ℝ)^(s/a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)) (by positivity)
  by_cases ht : ∀ u, 0<u → u<2*a → ¬ n∣u*h
  · exact (largo hf hR hc hh hu hs hp ha ht).trans (aux _ (le_max_right ..))
  push Not at ht
  obtain ⟨t,ht,ht',hd⟩ := ht
  exact (corto he hR hc hh hu hs hp ha ho ht ht' hd).trans (aux _ (le_max_left ..))

theorem todos (he : Estimacion 3 60000 K) (hf : Estimacion 48 384 J)
    (hR : CotaRhin) (hc : CicloPropio n x) (hh : 0<h) (hu : h<n)
    (hs : desacuerdos n x (iterar h x)≤s) (hp : 82≤s) :
    (n:ℝ)≤(constante 2 K J:ℝ)*s*(7/5:ℝ)^(s/2) := by
  apply orden (a:=2) he hf hR hc hh hu hs hp (by decide)
  intro t ht ht'
  rw [show t=1 by omega,one_mul]
  exact Nat.not_dvd_of_pos_of_lt hh hu

#check orden
#check todos
#print axioms orden
#print axioms todos
end Camaleonas.Doble
