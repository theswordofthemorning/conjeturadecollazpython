/- Un error frente a una palabra periódica cubre, tras desplazarlo,
   a lo sumo dos discrepancias. Si hay cierre, se separan los retornos. -/
import EscalasIntervalos
import PlantillasVariables
namespace Camaleonas.Intervalos
open Salidas Subespacios Finset PasoGiro
variable {k h n x L a j d : ℕ} {I : Finset ℕ} {w : ℕ → ℕ}

def Error (x : ℕ) (w : ℕ → ℕ) (t : ℕ) := iterar t x%2≠w t

theorem trasladar (hw : ∀ t, w (t+h)=w t) (hk : h+k≤n)
    (hc : Cubre (Error x w) n L I) :
    ∃ J : Finset ℕ, J.card≤2*I.card ∧
      Cubre (Distinta x (iterar h x)) k L J := by
  refine ⟨I∪I.image (·-h),?_,?_⟩
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  intro t ht hd
  by_cases he : Error x w t
  · obtain ⟨u,hu,hv⟩ := hc t (by omega) he
    exact ⟨u,mem_union.mpr (.inl hu),hv⟩
  have hf : Error x w (h+t) := by
    unfold Distinta at hd
    unfold Error at *
    rw [←sumar] at hd
    rw [add_comm h,hw,add_comm t]
    exact fun eq => hd ((not_ne_iff.mp he).trans eq.symm)
  obtain ⟨u,hu,h1,h2⟩ := hc (h+t) (by omega) hf
  exact ⟨u-h,mem_union.mpr (.inr (mem_image_of_mem (fun v => v-h) hu)),by omega,by omega⟩

theorem separados (hL : 0<L) (hd : L≤d)
    (hc : Cubre (Error x w) n L I)
    (ha : ∀ v<j, a+v*d<n ∧ Error x w (a+v*d)) : j≤I.card := by
  have hp : 0<d := by omega
  rw [←card_range j]
  apply card_le_card_of_surjOn (fun u => (u+L-1-a)/d)
  intro v hv
  obtain ⟨ht,he⟩ := ha v (mem_range.mp hv)
  obtain ⟨u,hu,h1,h2⟩ := hc _ ht he
  refine ⟨u,hu,le_antisymm ?_ ?_⟩
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
    omega
  · rw [Nat.le_div_iff_mul_le hp]; omega

theorem vueltas_con_error (hw : ∀ t, w (t+h)=w t) (hh : 0<h) (hL : 0<L)
    (hk : 2*k≤n) (hc : Cubre (Error x w) n L I)
    (he : iterar k x=iterar k (iterar h x))
    (hf : ∃ i<h, iterar (k+i) x%2≠w (k+i)) : k/(h+L)≤I.card := by
  obtain ⟨i,hi,hi'⟩ := hf
  have hv : iterar h (iterar k x)=iterar k x := by
    rw [←sumar,add_comm,sumar]; exact he.symm
  let d := (L/h+1)*h
  have hd : L≤d ∧ h≤d ∧ d≤h+L := by
    unfold d
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self L h
    have := Nat.mod_add_div L h
    have := Nat.mod_lt L hh
    rw [mul_comm (L/h) h]
    omega
  have hp (u : ℕ) : w (k+h*u+i)=w (k+i) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,show k+(h*u+h)+i=k+h*u+i+h by omega,hw,ih]
  apply separados hL hd.1 hc (a:=k+i)
  intro v hv'
  constructor
  · have ht := (Nat.mul_le_mul hv' hd.2.2).trans (Nat.div_mul_le_self k (h+L))
    rw [Nat.succ_mul] at ht
    omega
  · have ht : k+i+v*d=k+h*(v*(L/h+1))+i := by unfold d; ring
    unfold Error
    rw [ht,hp,sumar,sumar,vueltas hv,←sumar]
    exact hi'

#print axioms trasladar
#print axioms separados
#print axioms vueltas_con_error
end Camaleonas.Intervalos
