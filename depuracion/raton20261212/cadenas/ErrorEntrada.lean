/- El coste del pequeño término aditivo se suma uniformemente
   sobre cualquier lectura sin valores repetidos. -/
import PesosEntrada
namespace Camaleonas.Entradas
open Salidas Huecos Repeticiones Finset Real PasoGiro
variable {b n x : ℕ}

def Distintos (x n : ℕ) := Set.InjOn (fun t => iterar t x) ↑(range n)

theorem z_arriba (x t : ℕ) : z x (t+1)-z x t+1 ≤
    (1+beta)*↑(iterar t x%2:ℕ) + 2*w 1 (iterar t x) := by
  by_cases hp : iterar t x%2=0
  · rw [hp,Nat.cast_zero,mul_zero,zero_add]
    let u := iterar t x
    have h : 2*((T u:ℝ)+1)=((u:ℝ)+1)*(1+1/((u:ℝ)+1)) := by
      have hv : 2*((T u:ℝ)+1)=(u:ℝ)+2 := by
        exact_mod_cast (show 2*(T u+1)=u+2 by unfold T u; split <;> omega)
      rw [hv]
      field_simp; ring
    have he := congrArg log h
    rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity)] at he
    have hi := log_le_sub_one_of_pos (show (0:ℝ)<1+1/((u:ℝ)+1) by positivity)
    have hd : 1≤2*log 2 := by
      have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    have hj := mul_le_mul_of_nonneg_right hd (show 0≤1/((u:ℝ)+1) by positivity)
    unfold z w
    rw [sumar,Nat.cast_one,add_comm (1:ℝ)]
    change log ((T u:ℝ)+1)/log 2-log ((u:ℝ)+1)/log 2+1≤2*(1/((u:ℝ)+1))
    rw [←sub_div,←le_sub_iff_add_le,div_le_iff₀ (log_pos (by norm_num))]
    linarith only [hi,he,hj]
  rw [show iterar t x%2=1 by omega,Nat.cast_one,mul_one]
  linarith [(z_paso x t).2,w_pos (by decide : 0<1) (iterar t x)]

theorem valores_distintos (hx : 0<x) (hd : Distintos x n) :
    (∑ t ∈ range n, (w 1 (iterar t x))^2)≤1 := by
  let I := (range n).image (fun t => iterar t x)
  let L := I.sup id
  have ht : I⊆Ico 1 (1+L) := by
    intro u hu
    have hh : u≤L := le_sup (f:=id) hu
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    exact mem_Ico.mpr ⟨iterado_positivo hx t,by omega⟩
  have he := sum_image (s:=range n) (f:=fun i => (w 1 i)^2) hd
  rw [←he]
  refine (sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)).trans ?_
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp_rw [Nat.add_comm 1]
  have hi := sum_le_sum (s:=range L) (fun t _ => w_cuadrado (by decide : 0<1) t)
  rw [sum_range_sub'] at hi
  linarith [w_uno (by decide : 0<1) 0,w_pos (by decide : 0<1) L]

theorem errores (hx : 0<x) (hb : 0<b) (hd : Distintos x n) :
    (∑ t ∈ range n, 2*w 1 (iterar t x)*w b t)≤3 := by
  have hi := sum_le_sum (s:=range n) (fun t _ =>
    show 2*w 1 (iterar t x)*w b t ≤ (w 1 (iterar t x))^2+(w b t)^2 by
      nlinarith [sq_nonneg (w 1 (iterar t x)-w b t)])
  rw [sum_add_distrib] at hi
  linarith [valores_distintos hx hd,w_dos hb n]

#print axioms z_arriba
#print axioms valores_distintos
#print axioms errores
end Camaleonas.Entradas
