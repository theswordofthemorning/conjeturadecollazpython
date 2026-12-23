import CodexBPoda27

/- Codex B · Control multiplicativo exacto de los términos +1.
   La distancia entre impares distintos permite cancelar un
   producto de razones de paso doce. Todo se hace en naturales. -/
namespace CodexBSexta
open Finset
variable {a x m : ℕ} {s : Finset ℕ}

def base (x : ℕ) := 6*x-5

theorem positiva (p : 0<x) : 0<base x := by unfold base;omega

theorem sexto (p : 0<x) :
    base x*(3*x+1)^6 ≤ (base x+12)*(3*x)^6 := by
  have e : base x+5=2*(3*x) := by unfold base;omega
  have t (q : ℕ) : 2*q*(q+1)^6+5*q^6 ≤ (2*q+12)*q^6+5*(q+1)^6 := by
    ring_nf
    omega
  have q := t (3*x)
  rw [←e,add_mul,add_mul] at q
  linarith only [q]

def regular (m : ℕ) (s : Finset ℕ) := ∀ x∈s, m≤x ∧ x%2=1

theorem distancia (p : 0<m) (h : regular m s) (l : m≤a) (u : a%2=1)
    (g : ∀ x∈s, x<a) : base m+12*s.card≤base a := by
  have f := card_le_card_of_injOn (s:=s) (t:=range ((a-m)/2)) (fun x=>(x-m)/2)
    (by intro x v;obtain ⟨e,k⟩ := h x v;have := g x v;exact mem_range.mpr (by change (x-m)/2<(a-m)/2;omega))
    (by
      intro x b y c d
      obtain ⟨j,i⟩ := h x b
      obtain ⟨k,w⟩ := h y c
      change (x-m)/2=(y-m)/2 at d
      omega)
  rw [card_range] at f
  unfold base
  omega

theorem telescopio (p : 0<m) (h : regular m s) :
    base m*(∏ x∈s,(base x+12)) ≤ (base m+12*s.card)*(∏ x∈s,base x) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s g ih =>
    have l : a∉s := fun w=>(g a w).false
    obtain ⟨a1,a2⟩ := h a (mem_insert_self _ _)
    have f : regular m s := fun x t=>h x (mem_insert_of_mem t)
    have j := distancia p f a1 a2 g
    rw [prod_insert l,prod_insert l,card_insert_of_notMem l]
    calc
      _ = (base a+12)*(base m*∏ x∈s,(base x+12)) := by ring
      _ ≤ (base a+12)*((base m+12*s.card)*∏ x∈s,base x) := Nat.mul_le_mul_left _ (ih f)
      _ ≤ _ := by
        have r := Nat.mul_le_mul_right (12*∏ x∈s,base x) j
        linarith only [r]

end CodexBSexta

#print axioms CodexBSexta.sexto
#print axioms CodexBSexta.telescopio
