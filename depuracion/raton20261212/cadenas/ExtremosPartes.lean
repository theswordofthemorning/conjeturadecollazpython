/- El coste de las etiquetas nulas se reparte entre piezas completas
   y extremos de longitud h. -/
import PartirMasa
namespace Camaleonas.Repeticiones
open Salidas Huecos Finset
open scoped Classical
variable {x n b K : ℕ} {p : Parte} {S : Finset Parte}

def grandes (S : Finset Parte) (b K : ℕ) := S.filter (fun p => b+p.a<K*p.h)

theorem tope_parte (b a l x : ℕ) (c : ℕ → ℕ) :
    (∑ i ∈ Ico a (a+l), carga x c i/((b:ℝ)+i))≤(1+beta)*masa (b+a) l := by
  rw [←intervalo b a l,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (carga_tope x c i).trans (by split <;> linarith [beta_pos])

theorem cargo (hl : Lectura x n S) (hp : p ∈ S) (hb : 0<b) (hk : 0<K) :
    (∑ i ∈ Ico p.a (p.a+p.l), carga x (codigo S b K) i/((b:ℝ)+i))≤
      (1+beta)*((if b+p.a<K*p.h then masa (b+p.a) p.l else 0)+1/(K:ℝ)) := by
  have hu := hl.palabras p hp
  have hh := hu.cabe
  have hv : 0≤1+beta := by linarith [beta_pos]
  split
  · exact (tope_parte _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hv)
  · rename_i hs
    have ha : p.a≤p.a+p.l-p.h := by omega
    have hd : p.a+p.l-p.h≤p.a+p.l := by omega
    rw [zero_add,←sum_Ico_consecutive _ ha hd]
    have hz : (∑ i ∈ Ico p.a (p.a+p.l-p.h),
        carga x (codigo S b K) i/((b:ℝ)+i))=0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      have h3 : activo b K p i := ⟨by omega,h1,by omega⟩
      have h4 : dentro p i := ⟨h1,by omega⟩
      rw [carga,pago,propio hl hp h4,if_pos h3,if_neg hu.positivo.ne',sub_self,zero_div]
    rw [hz,zero_add]
    have ht := tope_parte b (p.a+p.l-p.h) p.h x (codigo S b K)
    rw [Nat.sub_add_cancel (by omega : p.h≤p.a+p.l)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (resto p hh hb hk (by omega)) hv)

theorem extremos (hl : Lectura x n S) (hb : 0<b) (hk : 0<K) :
    suma b n (carga x (codigo S b K)) ≤
      (1+beta)*((∑ p ∈ grandes S b K, masa (b+p.a) p.l)+S.card/(K:ℝ)) := by
  unfold suma
  rw [descomponer hl]
  refine (sum_le_sum (fun _ hp => cargo hl hp hb hk)).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one_div,grandes,sum_filter]

#print axioms cargo
#print axioms extremos
end Camaleonas.Repeticiones
