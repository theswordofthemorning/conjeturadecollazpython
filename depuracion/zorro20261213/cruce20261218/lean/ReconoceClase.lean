import MediaDeClase

/-!
  Programa finito. Se comparan todos los términos de dos prefijos
  de C con fechas independientes. Se cobra el mínimo observado en
  el origen y sólo si se encontró una reunión con el destino.
-/
namespace Futuro
open CollatzLocal CollatzLocal.Ceiling
open Raices IgualdadIdentitaria Finset

def reconoce (x y a b : ℕ) : Bool :=
  (List.range (a+1)).any fun i =>
    (List.range (b+1)).any fun j => camino i y == camino j x

def menor_visto (y : ℕ) : ℕ → ℕ
  | 0 => y
  | n+1 => min (menor_visto y n) (camino (n+1) y)

def cobro (x y a b : ℕ) : ℕ :=
  if reconoce x y a b then menor_visto y a else 0

def dato (x y : ℕ) := cobro x y (Lector.largo y) (Lector.doble y)
def lectura (x M r N : ℕ) := ∑ i∈range N,dato x (M*i+r)

variable {a b x y i j k t : ℕ}

theorem lee :
    reconoce x y a b ↔ ∃ i≤a, ∃ j≤b, collatz^[i] y=collatz^[j] x := by
  simp only [reconoce,List.any_eq_true,List.mem_range,beq_iff_eq,reloj,Nat.lt_succ_iff]

theorem certificado (h : reconoce x y a b) : Identicos x y := by
  obtain ⟨i,_,j,_,he⟩ := lee.mp h
  exact identicos.mpr ⟨j,i,he.symm⟩

theorem visto (y a : ℕ) :
    (∃ i≤a, collatz^[i] y=menor_visto y a) ∧
      (∀ i≤a, menor_visto y a≤collatz^[i] y) := by
  induction a with
  | zero => exact ⟨⟨0,le_rfl,rfl⟩,fun i hi => by rw [Nat.le_zero.mp hi];exact le_rfl⟩
  | succ a ih =>
    rw [menor_visto,reloj]
    constructor
    · rcases le_total (menor_visto y a) (collatz^[a+1] y) with h|h
      · obtain ⟨i,hi,he⟩ := ih.1
        exact ⟨i,by omega,he.trans (min_eq_left h).symm⟩
      exact ⟨_,le_rfl,(min_eq_right h).symm⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with e|e
    · rw [e]
      exact min_le_right _ _
    exact (min_le_left _ _).trans (ih.2 _ (Nat.le_of_lt_succ e))

theorem observa (y a : ℕ) : menor_visto y a=observed y a := by
  obtain ⟨j,hj,he⟩ := mem_image.mp (min'_mem ((range (a+1)).image fun j => collatz^[j] y)
    ⟨y,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩)
  obtain ⟨⟨i,hi,hh⟩,hv⟩ := visto y a
  exact le_antisymm ((hv _ (Nat.le_of_lt_succ (mem_range.mp hj))).trans_eq he)
    ((observed_le hi _).trans_eq hh)

theorem vale (h : reconoce x y a b) :
    minimo y≤cobro x y a b ∧ ∃ i≤b, cobro x y a b≤collatz^[i] x := by
  rw [cobro,ite_eq_left h,observa]
  obtain ⟨i,hi,j,hj,he⟩ := lee.mp h
  exact ⟨inferior y a,j,hj,(observed_le hi _).trans_eq he⟩

#print axioms lee
#print axioms certificado
#print axioms observa
#print axioms vale
end Futuro
