/- Una referencia periódica arbitraria. Cada diferencia con el
   desplazamiento h obliga a un error en uno de los dos extremos. -/
import ConclusionesSubespacios
namespace Camaleonas.Subespacios
open Salidas Finset PasoGiro
variable {n x h k a b : ℕ} {w : ℕ → ℕ}

def falla (x : ℕ) (w : ℕ → ℕ) (t : ℕ) :=
  if iterar t x%2=w t then (0:ℕ) else 1

def errores (n x : ℕ) (w : ℕ → ℕ) := ∑ i ∈ range n, falla x w i

theorem errores_mono (x : ℕ) (w : ℕ → ℕ) (hk : k≤n) :
    errores k x w≤errores n x w := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)

theorem ambos_extremos (hw : ∀ t, w (t+h)=w t) (hk : h+k≤n) :
    desacuerdos k x (iterar h x)≤2*errores n x w := by
  rw [cantidad_desacuerdos]
  have hu : (∑ i ∈ range k, falla x w (h+i)) ≤ errores n x w := by
    have hl := errores_mono x w hk
    unfold errores at hl ⊢
    rw [sum_range_add] at hl
    omega
  rw [two_mul]
  refine le_trans ?_ (Nat.add_le_add (errores_mono x w (show k≤n by omega)) hu)
  unfold errores
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold falla
  rw [←sumar,add_comm h,hw]
  split <;> split <;> split <;> omega

theorem error_por_vuelta (hw : ∀ t, w (t+h)=w t)
    (he : iterar k x=iterar k (iterar h x))
    (hf : ∃ i<h, iterar (k+i) x%2≠w (k+i)) (j : ℕ) :
    j≤errores (k+h*j) x w := by
  obtain ⟨i,hi,hd⟩ := hf
  have hv : iterar h (iterar k x)=iterar k x := by
    rw [←sumar,add_comm,sumar]; exact he.symm
  have hp (u : ℕ) : w (k+h*u+i)=w (k+i) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ,show k+(h*u+h)+i=k+h*u+i+h by omega,hw,ih]
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hj : falla x w (k+h*j+i)=1 := by
      have ht : iterar (k+h*j+i) x=iterar (k+i) x := by
        rw [sumar,sumar,vueltas hv,sumar]
      rw [falla,ht,hp,if_neg hd]
    have hr : 1≤∑ v ∈ range h, falla x w (k+h*j+v) := by
      exact hj.ge.trans (single_le_sum (f:=fun v => falla x w (k+h*j+v))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
    rw [Nat.mul_succ,←add_assoc,errores,sum_range_add]
    exact Nat.add_le_add ih hr

theorem cola_exacta (hw : ∀ t, w (t+h)=w t) (hh : 0<h)
    (he : iterar k x=iterar k (iterar h x))
    (hf : ∀ i<h, iterar (k+i) x%2=w (k+i)) :
    ∀ i, iterar (k+i) x%2=w (k+i) := by
  have hv : iterar h (iterar k x)=iterar k x := by
    rw [←sumar,add_comm,sumar]; exact he.symm
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i<h
    · exact hf i hi
    have hu : iterar (k+i) x=iterar (k+(i-h)) x := by
      rw [show k+i=k+h+(i-h) by omega,sumar,sumar,hv,sumar]
    rw [hu,ih (i-h) (by omega),←hw (k+(i-h)),show k+(i-h)+h=k+i by omega]

#print axioms ambos_extremos
#print axioms error_por_vuelta
#print axioms cola_exacta
end Camaleonas.Subespacios
