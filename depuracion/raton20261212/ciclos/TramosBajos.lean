/- Con a lo sumo ochenta desacuerdos, los valores inferiores a 2^130 sólo
   pueden ocupar pocos tramos de 195 pasos cuando el periodo es grande. -/
import PlazoDesacuerdos
namespace Camaleonas
open Salidas

def umbralLargo : Nat := 630118245525664765
def topeOchenta : Nat := 7354673373747273033

set_option maxRecDepth 4096 in
theorem numeros_plazo :
    plazoD (15*(65+1)+64) 80 < 2^65 ∧
    plazoD (129+64) 80 < topeOchenta ∧
    plazoD 195 75+plazoD 195 40<umbralLargo ∧
    plazoD 195 75+2*plazoD 195 4<umbralLargo := by
  decide +kernel

theorem plazo_por_potencia (l : Nat) (hl : 65≤l) :
    plazoD (15*(l+1)+64) 80 < 2^l := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  induction t with
  | zero => exact numeros_plazo.1
  | succ t ih =>
    have hh := plazo_doble 80 (15*(65+t+1)+64)
    have ht := Nat.le_trans (plazo_mono (by omega :
      15*(65+(t+1)+1)+64≤2*(15*(65+t+1)+64)) (Nat.le_refl _)) hh
    rw [←Nat.add_assoc,Nat.pow_succ']
    exact Nat.lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide))

theorem factor_cuarenta {s : Nat} (hs : s≤80) : 3^(s/2)≤2^64 :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (show s/2≤40 by omega)) (by decide)

theorem ciclo_menor_65 {n x y : Nat} (hr : Rotacion n x y)
    (hd : desacuerdos n x y≤80) (hm : x≤n^15) : n<2^65 := by
  apply Nat.lt_of_not_ge
  intro hn
  have hp : n≠0 := by have := hr.longitud; omega
  have hl := (Nat.le_log2 hp).mpr hn
  have hh := Nat.pow_lt_pow_left (Nat.lt_log2_self (n:=n)) (by decide : 15≠0)
  rw [←Nat.pow_mul,Nat.mul_comm (n.log2+1)] at hh
  have ht := plazo_ciclo hr (Nat.lt_of_le_of_lt hm hh) (factor_cuarenta hd)
  have hu := Nat.lt_of_lt_of_le ht (plazo_mono (Nat.le_refl _) hd)
  exact Nat.not_lt_of_le (Nat.log2_self_le hp) (Nat.lt_trans hu (plazo_por_potencia _ hl))

theorem ciclo_menor_tope {n x y : Nat} (hr : Rotacion n x y)
    (hd : desacuerdos n x y≤80) (hx : x<2^129) : n<topeOchenta := by
  have ht := plazo_ciclo hr hx (factor_cuarenta hd)
  exact Nat.lt_trans (Nat.lt_of_lt_of_le ht (plazo_mono (Nat.le_refl _) hd)) numeros_plazo.2.1

def Bajo (n x i : Nat) := i<n ∧ iterar i x<2^130

theorem plazo_entre_bajos {n x y i j s : Nat} (hr : Rotacion n x y)
    (hd : desacuerdos n x y≤80) (hi : Bajo n x i) (hij : i≤j) (hj : j≤n)
    (hs : desacuerdos j x y≤desacuerdos i x y+s) : j-i<plazoD 195 s := by
  obtain ⟨hp,he⟩ := girar_par hr i (by omega)
  have hc := cociente_rotacion hp
  rw [he] at hc
  have hy := Nat.le_trans hc (Nat.mul_le_mul (factor_cuarenta hd) hi.2)
  rw [←Nat.pow_add] at hy
  have hx' : iterar i x<2^195 := Nat.lt_of_lt_of_le hi.2 (by decide)
  have hy' : iterar i y<2^195 := Nat.lt_of_lt_of_le (show iterar i y<2^(64+130) from hy) (by decide)
  have hl := desacuerdos_suma i (j-i) x y
  rw [Nat.add_sub_of_le hij] at hl
  exact plazo_desacuerdos hx' hy' (by omega)
    (by rw [←sumar,←sumar,Nat.add_sub_of_le hij]; exact (girar_par hr j hj).1.distinta)

theorem una_etiqueta {n x y i j : Nat} (hr : Rotacion n x y)
    (hd : desacuerdos n x y≤80) (hi : Bajo n x i) (hij : i≤j) (hj : j≤n)
    (hs : desacuerdos j x y=desacuerdos i x y) : j<i+195 := by
  have ht := plazo_entre_bajos (s:=0) hr hd hi hij hj (by omega)
  rw [plazoD] at ht
  omega

theorem extremos_bajos {n x y i : Nat} (hr : Rotacion n x y)
    (hd : desacuerdos n x y≤80) (hx : x<2^129) (hn : umbralLargo≤n)
    (hi : Bajo n x i) : desacuerdos i x y≤4 ∨ 76≤desacuerdos i x y := by
  have hz : Bajo n x 0 := ⟨hr.longitud,Nat.lt_of_lt_of_le hx (by decide)⟩
  have hj := hi.1
  have ht := numeros_plazo.2.2.1
  apply Classical.byContradiction
  intro hh
  by_cases hv : desacuerdos i x y≤40
  · have ha := plazo_entre_bajos (s:=40) hr hd hz (by omega) (Nat.le_of_lt hj) (by omega)
    have hb := plazo_entre_bajos (s:=75) hr hd hi (Nat.le_of_lt hj) (Nat.le_refl _) (by omega)
    omega
  have ha := plazo_entre_bajos (s:=75) hr hd hz (by omega) (Nat.le_of_lt hj) (by omega)
  have hb := plazo_entre_bajos (s:=40) hr hd hi (Nat.le_of_lt hj) (Nat.le_refl _) (by omega)
  omega

theorem separar_extremos {n x y i j : Nat} (hr : Rotacion n x y)
    (hd : desacuerdos n x y≤80) (hx : x<2^129) (hn : umbralLargo≤n)
    (hi : Bajo n x i) (hj : Bajo n x j)
    (hl : desacuerdos i x y≤4) (hu : 76≤desacuerdos j x y) :
    desacuerdos i x y + 76 ≤ desacuerdos j x y := by
  have hz : Bajo n x 0 := ⟨hr.longitud,Nat.lt_of_lt_of_le hx (by decide)⟩
  have hij : i≤j := by
    apply Nat.le_of_not_gt
    intro h
    have ht := desacuerdos_suma j (i-j) x y
    rw [Nat.add_sub_of_le (Nat.le_of_lt h)] at ht
    omega
  have h1 := hi.1
  have h2 := hj.1
  have ht := numeros_plazo.2.2.2
  apply Nat.le_of_not_gt
  intro hh
  have ha := plazo_entre_bajos (s:=4) hr hd hz (by omega) (Nat.le_of_lt h1) (by omega)
  have hb := plazo_entre_bajos (s:=75) hr hd hi hij (Nat.le_of_lt h2) (by omega)
  have hc := plazo_entre_bajos (s:=4) hr hd hj (Nat.le_of_lt h2) (Nat.le_refl _) (by omega)
  omega

#print axioms numeros_plazo
#print axioms ciclo_menor_65
#print axioms ciclo_menor_tope
#print axioms una_etiqueta
#print axioms extremos_bajos
#print axioms separar_extremos
end Camaleonas
