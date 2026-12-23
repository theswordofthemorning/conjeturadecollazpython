import CodexBDenominadorDelDibujo

/- Codex B · Versión elemental del producto de Perdices.
   Para este uso basta el factor n+1. Se trabaja en naturales,
   con inyectividad únicamente hasta la fecha indicada. -/
namespace CodexBProductoSinRepetir
open Salidas (iterar T)
open Reinicios (peso)
open Finset
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {n x : ℕ}
set_option maxHeartbeats 1650000

theorem telescopio (s : Finset ℕ) (p : ∀ a∈s, 0<a) :
    (∏ a∈s, (a+1)) ≤ (s.card+1)*∏ a∈s, a := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s t ih =>
    have z : a∉s := fun h=>(t _ h).false
    have u := ih (fun y l=>p _ (mem_insert_of_mem l))
    have k : s⊆Icc 1 (a-1) := fun y h=>mem_Icc.mpr
      ⟨p _ (mem_insert_of_mem h),by have := t y h;omega⟩
    have f := Finset.card_le_card k
    rw [Nat.card_Icc] at f
    have r : s.card+1≤a := by have := p _ (mem_insert_self _ _);omega
    rw [prod_insert z,prod_insert z,card_insert_of_notMem z]
    calc
      _ ≤ _ := Nat.mul_le_mul_left (a+1) u
      _ = (a*(s.card+1)+(s.card+1))*(∏ y∈s, y) := by ring
      _ ≤ (a*(s.card+1)+a)*(∏ y∈s, y) := Nat.mul_le_mul_right _ (Nat.add_le_add_left r _)
      _ = _ := by ring

theorem paso (y : ℕ) : 2*T y≤3^(y%2)*(y+1) := by
  rcases (show y%2=0 ∨ y%2=1 by omega) with t|t
  · rw [T,ite_eq_left t,t,pow_zero,one_mul];omega
  rw [T,ite_eq_right (by omega),t,pow_one];omega

theorem producto (n x : ℕ) :
    2^n*iterar n x*(∏ i∈range n, iterar i x) ≤
    3^peso n x*x*∏ i∈range n, (iterar i x+1) := by
  induction n with
  | zero => simp [iterar,peso]
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ,pow_succ,CodexBVisita.paso,
      Cota.sumaPeso,show peso 1 (iterar n x) = iterar n x%2 by simp [peso],pow_add]
    calc
      _ = (2^n*iterar n x*(∏ i∈range n, iterar i x))*(2*T (iterar n x)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (paso _)
      _ = _ := by ring

theorem cota (p : 0<x) (f : Set.InjOn (fun i=>iterar i x) ↑(range n)) :
    2^n*iterar n x ≤ 3^peso n x*((n+1)*x) := by
  let v (i : ℕ) := iterar i x
  have k : ∀ i, 0<v i := fun i=>BasesPadres.positivo _ _ p
  have a := telescopio ((range n).image v) (by
    intro y h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact k i)
  rw [prod_image f,prod_image f,card_image_of_injOn f,card_range] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0<∏ i∈range n, iterar i x from
    Finset.prod_pos (fun i _=>k i))
  calc
    _ ≤ _ := producto n x
    _ ≤ _ := Nat.mul_le_mul_left _ a
    _ = _ := by ring

end CodexBProductoSinRepetir
#print axioms CodexBProductoSinRepetir.telescopio
#print axioms CodexBProductoSinRepetir.paso
#print axioms CodexBProductoSinRepetir.producto
#print axioms CodexBProductoSinRepetir.cota
