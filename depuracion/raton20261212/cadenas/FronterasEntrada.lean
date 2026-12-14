/- El potencial cuadrático de la altura se cancela en los extremos
   interiores. Se retiene la mitad de la caída del peso al cuadrado. -/
import PrecioEntrada
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real
variable {x n : ℕ} {w : ℕ → ℝ} {S : Finset Parte}

noncomputable def area (x : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ t ∈ range n, z x t*(w t)^2

noncomputable def caida (x : ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ t ∈ range n, (z x (t+1))^2*((w t)^2-(w (t+1))^2)/2

noncomputable def extremo (x : ℕ) (w : ℕ → ℝ) (t : ℕ) := (z x t)^2*(w t)^2

theorem telescopio (x n : ℕ) (w : ℕ → ℝ) :
    ∑ t ∈ range n, coste x w t =
    (1+beta)*(2*area x w n+beta*∑ t ∈ range n, (w t)^2)+
      extremo x w 0-extremo x w n-caida x w n := by
  unfold area caida
  rw [add_sub_assoc,←sum_range_sub' (extremo x w) n]
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  unfold coste aporte extremo
  ring

theorem partida (ha : Antitone w) (hn : ∀ i, 0≤w i) (hl : Lectura x n S) (hc : Abierta x S) :
    (2+beta)*(∑ p ∈ S, (usado w p)^2)+extremo x w n+caida x w n ≤
      (1+beta)*(2*area x w n+beta*∑ t ∈ range n, (w t)^2)+extremo x w 0 := by
  have hu := sum_le_sum (s:=S) (fun p h => por_pieza ha hn (hl.palabras p h) (hc p h))
  rw [←mul_sum,←descomponer hl,telescopio] at hu
  linarith

theorem balance (ha : Antitone w) (hn : ∀ i, 0≤w i) (hl : Lectura x n S) (hc : Abierta x S) :
    (2+beta)*(∑ p ∈ S, usado w p)^2 + S.card*(extremo x w n+caida x w n) ≤
      S.card*((1+beta)*(2*area x w n+beta*∑ t ∈ range n, (w t)^2)+extremo x w 0) := by
  have hv := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (usado w)
  simp at hv
  have hp := mul_le_mul_of_nonneg_left (partida ha hn hl hc) (Nat.cast_nonneg S.card)
  have hu := mul_le_mul_of_nonneg_left hv (show 0≤2+beta by linarith [beta_pos])
  linarith

theorem plano (hl : Lectura x n S) (hc : Abierta x S) :
    (2+beta)*(∑ p ∈ S, ↑(p.l-p.h:ℕ))^2+S.card*(z x n)^2 ≤
      S.card*((1+beta)*(2*(∑ t ∈ range n, z x t)+beta*n)+(z x 0)^2) := by
  simpa [area,extremo,caida,usado,mul_comm beta] using
    balance (w:=fun _ => 1) (fun _ _ _ => le_rfl) (by intros; norm_num) hl hc

#check balance
#print axioms telescopio
#print axioms partida
#print axioms balance
#print axioms plano
end Camaleonas.Entradas
