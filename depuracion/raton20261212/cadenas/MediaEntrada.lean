/- Dos sumaciones con el mismo peso armónico. La primera estima la
   altura por los impares. La segunda conserva su variación cuadrática. -/
import ErrorEntrada
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real
variable {b n x : ℕ}

noncomputable def impares (x b n : ℕ) :=
  ∑ t ∈ range n, (↑(iterar t x%2:ℕ):ℝ)*w b t

theorem anteriores (hb : 0<b) (x n : ℕ) :
    area x (w b) n ≤ (∑ t ∈ range n, (z x (t+1)-z x t)*w b t)+
      z x 0*w b 0+z x 0*(w b 0)^2 := by
  have hh : ∀ t, z x (t+1)*(w b (t+1))^2 ≤ (z x (t+1)-z x t)*w b t+
      (z x t*w b t-z x (t+1)*w b (t+1)) := by
    intro t
    linarith only [mul_le_mul_of_nonneg_left (w_cuadrado hb t) (z_pos x (t+1))]
  have hi := sum_le_sum (s:=range n) (fun t _ => hh t)
  rw [sum_add_distrib,sum_range_sub' (fun t => z x t*w b t)] at hi
  have he := sum_range_succ' (fun t => z x t*(w b t)^2) n
  rw [sum_range_succ] at he
  unfold area
  linarith only [hi,he,mul_nonneg (z_pos x n) (sq_nonneg (w b n)),
    mul_nonneg (z_pos x n) (w_pos hb n).le]

theorem media (hx : 0<x) (hx' : x<2^b) (hb : 0<b) (hd : Distintos x n) :
    area x (w b) n≤(1+beta)*impares x b n-masa b n+5 := by
  have hh := sum_le_sum (s:=range n) (fun t _ =>
    mul_le_mul_of_nonneg_right (z_arriba x t) (w_pos hb t).le)
  simp only [add_mul,one_mul,sum_add_distrib,mul_assoc beta,←mul_sum] at hh
  have he := (frontera hb hx').2
  have hu : z x 0*(w b 0)^2≤1 := by
    rw [sq,←mul_assoc]
    exact mul_le_one₀ he (w_pos hb 0).le (w_uno hb 0)
  have hv : masa b n=∑ t ∈ range n, w b t := rfl
  rw [hv]
  unfold impares
  linarith only [anteriores hb x n,hh,he,hu,errores hx hb hd]

noncomputable def dispersion (x b n : ℕ) (c : ℝ) :=
  ∑ t ∈ range n, (z x t*w b t-c)^2*w b t

theorem variacion (hb : 0<b) (hx : x<2^b) (n : ℕ) (c : ℝ) :
    dispersion x b n c+2*c*area x (w b) n ≤ caida x (w b) n+c^2*masa b n+1 := by
  have hh := sum_le_sum (s:=range n) (fun t _ =>
    mul_le_mul_of_nonneg_left (w_cubo hb t) (sq_nonneg (z x (t+1))))
  have hd := sum_range_succ' (fun t => (z x t)^2*(w b t)^3) n
  rw [sum_range_succ] at hd
  have he : (z x 0)^2*(w b 0)^3≤1 := by
    rw [pow_succ (w b 0) 2,←mul_assoc]
    exact mul_le_one₀ (frontera hb hx).1 (w_pos hb 0).le (w_uno hb 0)
  have hu : dispersion x b n c+2*c*area x (w b) n =
      (∑ t ∈ range n, (z x t)^2*(w b t)^3)+c^2*masa b n := by
    unfold area dispersion
    rw [show masa b n=∑ t ∈ range n, w b t from rfl,mul_sum,mul_sum,
      ←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  simp only [←mul_div_assoc] at hh
  unfold caida
  rw [hu]
  linarith only [hd,he,hh,mul_nonneg (sq_nonneg (z x n)) (pow_nonneg (w_pos hb n).le 3)]

#print axioms anteriores
#print axioms media
#print axioms variacion
end Camaleonas.Entradas
