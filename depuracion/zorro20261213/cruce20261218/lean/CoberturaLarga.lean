import PromedioSolapes

/-!
  Una canción interior queda cubierta si y sólo si hay una copia de
  longitud d entre sus d comienzos posibles. El largo total de lectura
  es 2*d−1. La corrección 1056 descuenta los cinco solapes cortos.
-/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

def fila (d i : ℕ) := (((d:ℝ)-i)-1)*descuento d i

theorem principio (hd : 10≤d) :
    ∑ i∈range (d-6), fila d i = ((d:ℝ)-1)*(15/2^(d+1)) := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [fila,vecino hd]
  intro i hi hn
  simp only [mem_range] at hi
  rw [fila,nulo (by omega) (by omega),mul_zero]

theorem termino (hd : 10≤d) (hv : v≤5) :
    fila d (d-1-v) = (v:ℝ)*((#(cruces 0 v):ℝ)*2^v/2^(d+d)) := by
  rw [fila]
  have ht : (d:ℝ)-↑(d-1-v)-1=v := by
    rw [Nat.cast_sub (by omega : v≤d-1),Nat.cast_sub (by omega : 1≤d)]
    push_cast
    ring
  rw [ht]
  rcases Nat.eq_zero_or_pos v with rfl|h
  · simp
  rw [corrige hd h hv]

theorem fin (hd : 10≤d) :
    ∑ i∈range 6, fila d (d-6+i) = 1056/2^(d+d) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := tabla
  simp only [sum_range_succ,sum_range_zero]
  rw [show d-6+0=d-1-5 by omega,termino hd (by decide)]
  rw [show d-6+1=d-1-4 by omega,termino hd (by decide)]
  rw [show d-6+2=d-1-3 by omega,termino hd (by decide)]
  rw [show d-6+3=d-1-2 by omega,termino hd (by decide)]
  rw [show d-6+4=d-1-1 by omega,termino hd (by decide)]
  rw [show d-6+5=d-1-0 by omega,termino hd (by decide)]
  rw [h1,h2,h3,h4,h5]
  norm_num
  ring

def cubierta (d x : ℕ) := toca d d x

def formula (d : ℕ) : ℝ := 15*((d:ℝ)+1)/2^(d+1)-1056/2^(d+d)

theorem cuenta_total (hd : 10≤d) :
    cuota d d = formula d := by
  rw [cuota_total,exacta (by omega)]
  have he : total d d=((d:ℝ)-1)*(15/2^(d+1))+1056/2^(d+d) := by
    change ∑ i∈range d, fila d i=_
    conv_lhs => arg 1;rw [show d=d-6+6 by omega]
    rw [sum_range_add,principio hd,fin hd]
  rw [he,formula,pow_succ]
  ring

theorem periodo (hd : 0<d) (n x : ℕ) :
    cubierta d (2^(2*d-1)*n+x) ↔ cubierta d x :=
  toca_local d d _ (by intros;omega) n x

theorem tasa_cubierta (hd : 10≤d) : tasa (cubierta d) (2*d-1)=formula d := by
  have he : Local (2*d-1) (marca (cubierta d)) :=
    fun n x => if_congr (periodo (by omega) n x) rfl rfl
  exact (he.sube (by omega : 2*d-1≤d+d)).symm.trans (cuenta_total hd)

theorem doce : tasa (cubierta 12) 23=12447/524288 := by
  rw [tasa_cubierta (by decide : 10≤12)]
  norm_num [formula]

#print axioms principio
#print axioms termino
#print axioms fin
#print axioms cuenta_total
#print axioms periodo
#print axioms tasa_cubierta
#print axioms doce
end
end Baile.Solape
