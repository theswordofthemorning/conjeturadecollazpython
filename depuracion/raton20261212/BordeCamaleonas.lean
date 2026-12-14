/- Primeras bajadas con muchas interrupciones. Una fase de nueve unos y otra de uno. -/
import TamanoCamaleonas
namespace Camaleonas
open Salidas TresUnos

def grande : Palabra := [true,true,true,true,true,true,true,true,true,false]
def subidas : Nat → Palabra
  | 0 => []
  | a+1 => subidas a ++ grande

def borde (a : Nat) : Nat → Palabra
  | 0 => subidas a
  | b+1 => borde a b ++ [true,false]

theorem largas (a : Nat) :
    (subidas a).length=10*a ∧ (subidas a).count true=9*a ∧
    (0<a → fin 0 (subidas a)=1 ∧ R (subidas a)=2*a) := by
  induction a with
  | zero => simp [subidas]
  | succ a ih =>
    obtain ⟨hl,hq,hr⟩ := ih
    rw [subidas,List.length_append,hl,List.count_append,hq]
    refine ⟨by rw [show grande.length=10 by rfl]; omega,
      by rw [show grande.count true=9 by decide]; omega,fun _ => ?_⟩
    by_cases h : a=0
    · subst a; decide +kernel
    obtain ⟨hf,hc⟩ := hr (by omega)
    rw [R] at hc
    rw [R,(anexar _ _ 0).1,(anexar _ _ 0).2,hf,hc]
    rw [show fin 1 grande=1 by decide +kernel,show coste 1 grande=2 by decide +kernel]
    exact ⟨rfl,by omega⟩

theorem medidas {a : Nat} (ha : 0<a) (b : Nat) :
    (borde a b).length=10*a+2*b ∧ (borde a b).count true=9*a+b ∧
    fin 0 (borde a b)=1 ∧ R (borde a b)=2*a+b := by
  induction b with
  | zero =>
    obtain ⟨hl,hq,hr⟩ := largas a
    simpa [borde] using And.intro hl (And.intro hq (hr ha))
  | succ b ih =>
    obtain ⟨hl,hq,hf,hc⟩ := ih
    rw [R] at hc
    rw [borde,List.length_append,hl,List.count_append,hq,R,
      (anexar _ _ 0).1,(anexar _ _ 0).2,hf,hc]
    change 10*a+2*b+2=_ ∧ 9*a+b+1=_ ∧ (1:Estado)=1 ∧ 2*a+b+1=_
    exact ⟨by omega,by omega,rfl,by omega⟩

def Firme (w : Palabra) := ∀ i, i≤w.length → 2^i ≤ 3^((w.take i).count true)

theorem prefijo {w : Palabra} (h : Firme w) : 2^w.length ≤ 3^(w.count true) := by
  simpa using h w.length (Nat.le_refl _)

theorem unir_firmes {w v : Palabra} (h : Firme w) (g : Firme v) : Firme (w++v) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases ht : i≤w.length
  · rw [List.take_append_of_le_length ht]
    exact h i ht
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge ht)
  subst i
  rw [List.take_append, show w.length+k-w.length=k by omega, List.take_of_length_le (by omega),List.count_append,
      Nat.pow_add, Nat.pow_add]
  exact Nat.mul_le_mul (prefijo h) (g k (by omega))

theorem sumar_cero {w : Palabra} (h : Firme w)
    (he : 2^(w.length+1)≤3^(w.count true)) : Firme (w++[false]) := by
  intro i hi
  by_cases ht : i≤w.length
  · rw [List.take_append_of_le_length ht]
    exact h i ht
  have hh : i=(w++[false]).length := by simp at hi ⊢; omega
  subst i
  rw [List.take_of_length_le (Nat.le_refl _)]
  simpa using he

theorem firmes {a : Nat} (ha : 0<a) (b : Nat)
    (h : 2^(10*a+2*b) ≤ 3^(9*a+b)) : Firme (borde a b) := by
  induction b with
  | zero =>
    suffices ∀ n, Firme (subidas n) from this a
    intro n
    induction n with
    | zero => intro i hi; simp [subidas] at hi; subst i; decide
    | succ n ih =>
      apply unir_firmes ih
      intro i hi
      exact (show ∀ k : Fin 11, 2^k.val ≤ 3^((grande.take k.val).count true) by
        decide +kernel) ⟨i,Nat.lt_succ_of_le hi⟩
  | succ b ih =>
    rw [show 10*a+2*(b+1)=10*a+2*b+2 by omega,Nat.pow_add,←Nat.add_assoc (9*a),Nat.pow_succ 3] at h
    have hc := Nat.le_of_mul_le_mul_right (Nat.le_trans
      (Nat.mul_le_mul_left (2^(10*a+2*b)) (by decide : 3≤2^2)) h) (by decide : 0<3)
    have ho : Firme [true] := by
      intro i hi
      have : i=0 ∨ i=1 := by simp at hi; omega
      rcases this with rfl|rfl <;> decide
    have ht := unir_firmes (ih hc) ho
    rw [borde,show [true,false]=[true]++[false] by rfl,←List.append_assoc]
    apply sumar_cero ht
    obtain ⟨hl,hq,_⟩ := medidas ha b
    rw [List.length_append,hl,List.count_append,hq]
    simpa [Nat.pow_succ,Nat.mul_assoc] using h

theorem contar_prefijo (x i j : Nat) (hi : i≤j) :
    ((bits j x).take i).count true=peso i x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [separar,List.take_append_of_le_length (by simp [bits_largo]),
    List.take_of_length_le (by simp [bits_largo]),(contar i x).1]

#print axioms medidas
#print axioms firmes
end Camaleonas
