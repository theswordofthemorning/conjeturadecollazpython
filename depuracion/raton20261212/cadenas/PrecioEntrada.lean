/- La suma se hace con pesos no negativos y no crecientes. -/
import AlturaAnterior
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Real Finset
variable {x u r n : ℕ} {w : ℕ → ℝ}

noncomputable def coste (x : ℕ) (w : ℕ → ℝ) (t : ℕ) :=
  aporte (z x t) (z x (t+1)) (w t) (w (t+1))

theorem coste_pos (ha : Antitone w) (hn : ∀ i, 0≤w i) (x t : ℕ) :
    0≤coste x w t :=
  aporte_pos (z_pos _ _) (z_pos _ _) (z_paso _ _).2 (hn _) (ha (by omega))

theorem acumulado (ha : Antitone w) (hn : ∀ i, 0≤w i) (hz : (r:ℝ)≤z x u) :
    (2+beta)*(∑ j ∈ range r, (2*↑(r-j:ℕ)-1)*(w (u+j))^2)+saldo r (z x u) (w u) ≤
      ∑ j ∈ range r, coste x w (u+j) := by
  induction r generalizing u with
  | zero => simp [saldo]
  | succ r ih =>
    rw [Nat.cast_succ] at hz
    obtain ⟨hi,hu⟩ := z_paso x u
    have hp := paso hz hi hu (hn (u+1)) (ha (Nat.le_succ u))
    have ht := ih (u:=u+1) (by linarith)
    rw [sum_range_succ',sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ,Nat.add_zero]
    simp only [show ∀ j, u+1+j=u+(j+1) by intro; omega] at ht
    unfold coste at ht ⊢
    linarith only [hp,ht]

theorem cuadrado_intervalo (ha : Antitone w) (hn : ∀ i, 0≤w i)
    (hz : (r:ℝ)≤z x u) :
    (2+beta)*(∑ j ∈ range r, w (u+j))^2 ≤ ∑ t ∈ Ico u (u+r), coste x w t := by
  have hd := acumulado ha hn hz
  have hv : 0≤saldo r (z x u) (w u) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz)) (sq_nonneg _)
  have hi := triangulo r (fun j => w (u+j))
    (fun _ _ h => ha (Nat.add_le_add_left h u)) (fun _ => hn _)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  refine le_trans ?_ ((le_add_of_nonneg_right hv).trans hd)
  apply mul_le_mul_of_nonneg_left _ (by linarith [beta_pos])
  simp_rw [sub_mul,one_mul,mul_assoc]
  rw [sum_sub_distrib,←mul_sum]
  exact le_sub_iff_add_le.mpr hi

noncomputable def usado (w : ℕ → ℝ) (p : Parte) :=
  ∑ j ∈ range (p.l-p.h), w (p.a+p.h+j)

theorem por_pieza (ha : Antitone w) (hn : ∀ i, 0≤w i)
    {p : Parte} (hp : Palabra x n p) (hs : SinRetorno x p) :
    (2+beta)*(usado w p)^2 ≤ ∑ t ∈ Ico p.a (p.a+p.l), coste x w t := by
  by_cases ht : p.h<p.l
  · obtain ⟨u,hu,hh⟩ := inicio_grande hp hs ht
    have hw : Ico u (u+(p.l-p.h)) ⊆ Ico p.a (p.a+p.l) := by
      intro t h
      obtain ⟨_,_⟩ := mem_Ico.mp h
      exact mem_Ico.mpr (by omega)
    refine le_trans ?_ ((cuadrado_intervalo ha hn (z_inicial hh)).trans
      (sum_le_sum_of_subset_of_nonneg hw (fun t _ _ => coste_pos ha hn x t)))
    apply mul_le_mul_of_nonneg_left _ (by linarith [beta_pos])
    unfold usado
    exact pow_le_pow_left₀ (sum_nonneg (fun i _ => hn _))
      (sum_le_sum (fun i _ => ha (by omega))) 2
  simp only [usado,Nat.sub_eq_zero_of_le (by omega : p.l≤p.h),range_zero,sum_empty,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  exact sum_nonneg (fun t _ => coste_pos ha hn x t)

#print axioms coste_pos
#print axioms acumulado
#print axioms cuadrado_intervalo
#print axioms por_pieza
end Camaleonas.Entradas
