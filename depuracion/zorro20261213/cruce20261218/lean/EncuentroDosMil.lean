import CosteDosMil
import LargosDosMil

/- Primera cita con relojes libres. Cada sitio anterior se excluye
   mediante los dos valores distintos que llegan inmediatamente a 8. -/
namespace Baile.Larga
open Salidas
variable {x y n m z : Nat}

theorem resto (n : Nat) : iterar n 8 ∈ [8,4,2,1] := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [sumar]
    exact (show ∀ t ∈ [8,4,2,1], iterar 1 t ∈ [8,4,2,1] by decide +kernel) _ ih

theorem ajenos (hz : z=5 ∨ z=16) (n : Nat) :
    iterar (n+1) z ≠ 5 ∧ iterar (n+1) z ≠ 16 := by
  have h : T z=8 := by rcases hz with rfl|rfl <;> decide +kernel
  rw [iterar,h]
  exact (show ∀ t ∈ [8,4,2,1], t≠5 ∧ t≠16 by decide +kernel) _ (resto n)

theorem separa (hx : iterar n x=5) (hy : iterar m x=16) : False := by
  rcases Nat.lt_trichotomy n m with h|h|h
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hi,show n+1+i=n+(i+1) by omega,sumar,hx] at hy
    exact (ajenos (.inl rfl) i).2 hy
  · rw [h,hy] at hx
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hi,show m+1+i=m+(i+1) by omega,sumar,hy] at hx
  exact (ajenos (.inr rfl) i).1 hx

theorem primera (i j : Nat) (h : iterar i a=iterar j b) :
    39710 ≤ i ∧ 39304 ≤ j := by
  constructor
  · apply Nat.le_of_not_gt
    intro t
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (by omega : i≤39709)
    have ha := previaA
    rw [hl,sumar,h,←sumar] at ha
    exact separa ha previaB
  apply Nat.le_of_not_gt
  intro t
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (by omega : j≤39303)
  have hb := previaB
  rw [hl,sumar,←h,←sumar] at hb
  exact separa previaA hb

theorem cita : iterar 39710 a=8 ∧ iterar 39304 b=8 := by
  rw [show 39710=39709+1 by decide,show 39304=39303+1 by decide,
    sumar,sumar 39303,previaA,previaB]
  exact ⟨rfl,rfl⟩

theorem unica (hx : iterar n x=8) :
    iterar (n+3) x=1 ∧ ∀ i<n+3, iterar i x≠1 := by
  refine ⟨by rw [sumar,hx];rfl,?_⟩
  intro i hi h
  by_cases he : i≤n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [sumar,h] at hx
    have ht (k : Nat) : iterar k 1=1 ∨ iterar k 1=2 := by
      induction k with
      | zero => exact .inl rfl
      | succ k ih =>
        rw [sumar]
        rcases ih with h|h <;> rw [h] <;> decide +kernel
    have := ht m
    omega
  have hy : i=n+1 ∨ i=n+2 := by omega
  rcases hy with rfl|rfl <;> rw [sumar,hx] at h
  · exact (by decide +kernel : iterar 1 8≠1) h
  exact (by decide +kernel : iterar 2 8≠1) h

theorem llegadas :
    (iterar 39713 a=1 ∧ ∀ i<39713, iterar i a≠1) ∧
    (iterar 39307 b=1 ∧ ∀ j<39307, iterar j b≠1) := ⟨unica cita.1,unica cita.2⟩

#print axioms resto
#print axioms ajenos
#print axioms separa
#print axioms primera
#print axioms cita
#print axioms unica
#print axioms llegadas
end Baile.Larga
