import CrucesCortos

/- Los cuatro tamaños cortos. Se incluyen la longitud 6, primera con
   15 firmas, y la 9, que ya alcanza la fórmula para d grande. -/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem tabla6 : varias 6 0=17 ∧ varias 6 1=6 ∧ varias 6 2=6 ∧ varias 6 3=5 ∧ varias 6 4=15 := by
  decide +kernel

theorem d6 : tasa (cubierta 6) 11=1221/2048 := by
  have he : Local 11 (marca (cubierta 6)) :=
    fun n x => if_congr (periodo (by decide : 0<6) n x) rfl rfl
  apply (he.sube (by decide : 11≤6+6)).symm.trans
  change cuota 6 6=_
  obtain ⟨h0,h1,h2,h3,h4⟩ := tabla6
  rw [cuota_total,exacta (by decide)]
  simp only [total,sum_range_succ,sum_range_zero,directa (by decide : 6≤6)]
  norm_num [h0,h1,h2,h3,h4]

theorem tabla7 : varias 7 0=15 ∧ varias 7 1=2 ∧ varias 7 2=6 ∧ varias 7 3=8 ∧ varias 7 4=11 ∧ varias 7 5=19 := by
  decide +kernel

theorem d7 : tasa (cubierta 7) 13=3329/8192 := by
  have he : Local 13 (marca (cubierta 7)) :=
    fun n x => if_congr (periodo (by decide : 0<7) n x) rfl rfl
  apply (he.sube (by decide : 13≤7+7)).symm.trans
  change cuota 7 7=_
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := tabla7
  rw [cuota_total,exacta (by decide)]
  simp only [total,sum_range_succ,sum_range_zero,directa (by decide : 6≤7)]
  norm_num [h0,h1,h2,h3,h4,h5]

theorem tabla8 : varias 8 0=15 ∧ varias 8 1=0 ∧ varias 8 2=2 ∧ varias 8 3=6 ∧ varias 8 4=8 ∧ varias 8 5=13 ∧ varias 8 6=23 := by
  decide +kernel

theorem d8 : tasa (cubierta 8) 15=8117/32768 := by
  have he : Local 15 (marca (cubierta 8)) :=
    fun n x => if_congr (periodo (by decide : 0<8) n x) rfl rfl
  apply (he.sube (by decide : 15≤8+8)).symm.trans
  change cuota 8 8=_
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := tabla8
  rw [cuota_total,exacta (by decide)]
  simp only [total,sum_range_succ,sum_range_zero,directa (by decide : 6≤8)]
  norm_num [h0,h1,h2,h3,h4,h5,h6]

theorem tabla9 : varias 9 0=15 ∧ varias 9 1=0 ∧ varias 9 2=0 ∧ varias 9 3=2 ∧ varias 9 4=6 ∧ varias 9 5=8 ∧ varias 9 6=14 ∧ varias 9 7=24 := by
  decide +kernel

theorem d9 : tasa (cubierta 9) 17=1167/8192 := by
  have he : Local 17 (marca (cubierta 9)) :=
    fun n x => if_congr (periodo (by decide : 0<9) n x) rfl rfl
  apply (he.sube (by decide : 17≤9+9)).symm.trans
  change cuota 9 9=_
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := tabla9
  rw [cuota_total,exacta (by decide)]
  simp only [total,sum_range_succ,sum_range_zero,directa (by decide : 6≤9)]
  norm_num [h0,h1,h2,h3,h4,h5,h6,h7]

theorem desde_nueve (hd : 9≤d) : tasa (cubierta d) (2*d-1)=formula d := by
  rcases hd.eq_or_lt with rfl|h
  · change tasa (cubierta 9) 17=_
    rw [d9]
    norm_num [formula]
  exact tasa_cubierta h

#print axioms tabla6
#print axioms tabla7
#print axioms tabla8
#print axioms tabla9
#print axioms d6
#print axioms d7
#print axioms d8
#print axioms d9
#print axioms desde_nueve
end
end Baile.Solape
