/- Tres pesos exactos. Sólo se consulta a orígenes coprimos con tres. -/
import InterpolarPeso
import FrecuenciaSesentaTres

namespace TresNiveles
open Salidas TresUnos FrecuenciaSesentaTres Copa

def Nivel (u q d w k A : Nat) : Prop :=
  ∀ y, y%3≠0 → peso (u*k) y = q*k → 27*2^(d*k)*A < 3^(w*k)*y

def Tres (k A : Nat) : Prop :=
  Nivel 654 412 85 34 k A ∧ Nivel 569 378 120 48 k A ∧ Nivel 449 330 200 80 k A

theorem transferir {u q d w k x A : Nat} (h : Nivel u q d w k A)
    (hl : d≤u) (hw : 5*w≤2*d) (hx : x%3≠0) (ha : x≤A)
    (hp : q*k ≤ peso (u*k) x) :
    q*k < peso (u*k-d*k) x + w*k := by
  apply Nat.lt_of_not_ge
  intro hi
  have h₁ := Nat.mul_le_mul_right k hw
  rw [Nat.mul_assoc, Nat.mul_assoc 2] at h₁
  obtain ⟨y,hy,he,hc,_⟩ := InterpolarPeso.interpolar hx
    (Nat.mul_le_mul_right k hl) h₁ hi hp
  exact Nat.not_lt_of_le (Nat.le_trans hc (Nat.mul_le_mul_left _ ha)) (h y hy he)

theorem menos {x k A : Nat} (h : Tres k A) (hx : x%3≠0) (ha : x≤A) :
    peso (654*k) x < 412*k := by
  apply Nat.lt_of_not_ge
  intro hp
  have h₁ := transferir h.1 (by decide) (by decide) hx ha hp
  rw [← Nat.sub_mul, show 654-85=569 by decide] at h₁
  have h₂ := transferir h.2.1 (by decide) (by decide) hx ha (by omega)
  rw [← Nat.sub_mul, show 569-120=449 by decide] at h₂
  have h₃ := transferir h.2.2 (by decide) (by decide) hx ha (by omega)
  rw [← Nat.sub_mul, show 449-200=249 by decide] at h₃
  have := PruebaM.peso_le (249*k) x
  omega

theorem unidad {x : Nat} (hx : 0<x) :
    ∃ t, t≤x.log2+1 ∧ iterar t x%3≠0 ∧ iterar t x≤2*x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2=0
    · obtain ⟨t,ht,hu,hc⟩ := ih (x/2) (by omega) (by omega)
      have he : T x=x/2 := by unfold T; rw [if_pos h]
      refine ⟨t+1,?_,?_,?_⟩
      · rw [Nat.log2_def x,if_pos (by omega : 2≤x)]
        omega
      · rw [iterar,he]
        exact hu
      · rw [iterar,he]
        omega
    · have ht : T x = (3*x+1)/2 := by unfold T; rw [if_neg h]
      have hu : 2*T x=3*x+1 := by omega
      exact ⟨1,by omega,show T x%3≠0 by omega,show T x≤2*x by omega⟩

theorem plazo {x k : Nat} (hx : 0<x) (hk : 63*(x.log2+2) ≤ 2*k) (h : Tres k (2*x)) :
    Antes x (654*k+x.log2+81) := by
  obtain ⟨t,ht,hu,hc⟩ := unidad hx
  have hp : 0<iterar t x := by omega
  have he : (iterar t x).log2 < x.log2+2 := by
    apply (Nat.log2_lt (by omega)).mpr
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=x)) (by decide : 0<2)
    rw [← Nat.pow_succ'] at hh
    exact Nat.lt_of_le_of_lt hc hh
  have hm := menos h hu hc
  have hr : Antes (iterar t x) (654*k+80) := by
    apply Classical.byContradiction
    intro hn
    have := alto hp hn
    omega
  obtain ⟨i,hi,hh⟩ := demorar hr
  exact ⟨i,by omega,hh⟩

theorem suficiente (h : ∀ A K, ∃ k, K ≤ k ∧ Tres k A) {x : Nat} (hx : 0<x) :
    Llega x := by
  obtain ⟨k,hk,ht⟩ := h (2*x) (32*(x.log2+2))
  obtain ⟨i,_,hi⟩ := plazo hx (by omega) ht
  exact ⟨i,hi⟩

def Cota (u q k C : Nat) : Prop :=
  ∀ y, y%3≠0 → peso (u*k) y=q*k →
    (2^u*q^q*(u-q)^(u-q))^k ≤ y*(u*k)^C*(u^u)^k

def Margen (u q d w : Nat) : Prop :=
  2^(d+1)*u^u ≤ 3^w*(2^u*q^q*(u-q)^(u-q))

set_option exponentiation.threshold 700 in
theorem margenes :
    Margen 654 412 85 34 ∧ Margen 569 378 120 48 ∧ Margen 449 330 200 80 := by
  unfold Margen
  decide +kernel

def Restriccion (C k : Nat) : Prop :=
  Cota 654 412 k C ∧ Cota 569 378 k C ∧ Cota 449 330 k C

#print axioms menos
#print axioms suficiente
#print axioms plazo
#print axioms margenes
end TresNiveles
