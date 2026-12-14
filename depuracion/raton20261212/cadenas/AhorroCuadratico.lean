/- Cota explícita para cualquier partición abierta y cualquier b>0.
   El ancho no necesita dominar al origen en esta desigualdad. -/
import TrianguloSolape
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset
variable {x n b : ℕ} {p : Parte} {S : Finset Parte}

theorem cuadrado_pieza (hp : Palabra x n p) (hs : SinRetorno x p) (hb : 0<b) :
    (solape b p)^2 ≤ 2*∑ t ∈ Ico p.a (p.a+p.l), carga x b t := by
  have hv (t : ℕ) : 0≤carga x b t := by unfold carga; positivity
  by_cases ht : p.h<p.l
  · obtain ⟨u,hu,hh⟩ := inicio_grande hp hs ht
    have hw : Ico u (u+(p.l-p.h)) ⊆ Ico p.a (p.a+p.l) := by
      intro t h
      obtain ⟨_,_⟩ := mem_Ico.mp h
      exact mem_Ico.mpr (by omega)
    have hz : solape b p≤masa (b+u) (p.l-p.h) := desplazar hb (by omega) _
    exact (pow_le_pow_left₀ (masa_pos _ _) hz 2).trans
      ((pago_triangular hb hh).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hw (fun t _ _ => hv t)) (by norm_num)))
  rw [solape,Nat.sub_eq_zero_of_le (by omega : p.l≤p.h)]
  have hh := sum_nonneg (s:=Ico p.a (p.a+p.l)) (fun t _ => hv t)
  simpa [masa,suma] using (mul_nonneg (by norm_num : (0:ℝ)≤2) hh)

theorem cuadrado (hl : Lectura x n S) (ha : Abierta x S) (hb : 0<b) :
    (∑ p ∈ S, solape b p)^2≤2*(S.card:ℝ)*∑ t ∈ range n, carga x b t := by
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (solape b)
  simp at hc
  have hu := sum_le_sum (s:=S) (fun p h => cuadrado_pieza (hl.palabras p h) (ha p h) hb)
  rw [←mul_sum,←descomponer hl] at hu
  rw [mul_comm 2,mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem guardar (hl : Lectura x n S) (b : ℕ) :
    masa b n=(∑ p ∈ S, masa (b+p.a) p.h)+(∑ p ∈ S, solape b p) := by
  rw [masa_total hl,←sum_add_distrib]
  apply sum_congr rfl
  intro p h
  have hw := suma_partir (b+p.a) p.h (p.l-p.h) (fun _ => 1)
  rw [Nat.add_sub_of_le (hl.palabras p h).cabe,add_assoc b p.a] at hw
  exact hw

#check cuadrado
#print axioms cuadrado_pieza
#print axioms cuadrado
#print axioms guardar
end Camaleonas.Repeticiones
