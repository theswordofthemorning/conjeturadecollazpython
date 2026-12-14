/- A peso fijo se alcanzan todos los números de tramos entre dos costes posibles. -/
import LecturaCamaleonas

namespace Camaleonas
open Salidas TresUnos

def Camino (u v : Palabra) := u.Perm v ∧
  ∀ k, R u ≤ k → k ≤ R v → ∃ w, u.Perm w ∧ R w=k

theorem corto {u v : Palabra} (h : u.Perm v) (hc : R v ≤ R u+1) : Camino u v := by
  refine ⟨h,?_⟩
  intro k hl hr
  by_cases hk : R u=k
  · exact ⟨u,List.Perm.refl u,hk⟩
  · exact ⟨v,h,by omega⟩

theorem unir_caminos {u v w : Palabra} (a : Camino u v) (b : Camino v w) : Camino u w := by
  refine ⟨a.1.trans b.1,?_⟩
  intro k hl hr
  by_cases h : k≤R v
  · exact a.2 k hl h
  obtain ⟨z,hz,he⟩ := b.2 k (by omega) hr
  exact ⟨z,a.1.trans hz,he⟩

theorem girar (a : Bool) (w : Palabra) : Camino (a::w) (w++[a]) := by
  apply corto
  · rw [List.perm_iff_count]
    intro i
    simp only [List.count_append,List.count_cons,List.count_nil,Nat.zero_add]
  have h := (juntar_palabras [a] w).1
  have hi := (juntar_palabras w [a]).2
  have : R [a]=1 := by cases a <;> rfl
  rw [List.singleton_append] at h
  omega

theorem rotar (u w : Palabra) : Camino (u++w) (w++u) := by
  induction u generalizing w with
  | nil => simp only [List.nil_append,List.append_nil]; exact corto (.refl _) (by omega)
  | cons b u ih =>
    rw [List.cons_append]
    have h := unir_caminos (girar b (u++w)) (by rw [List.append_assoc]; exact ih (w++[b]))
    simpa [List.append_assoc] using h

theorem par (a b : Bool) (w : Palabra) : Camino (a::b::w) (b::a::w) := by
  apply corto (List.Perm.swap b a w)
  have h := (juntar_palabras [a,b] w).1
  have hi := (juntar_palabras [b,a] w).2
  have : R [b,a]=1 := by cases a <;> cases b <;> rfl
  simp only [List.cons_append,List.nil_append] at h hi
  omega

theorem permutar {u v : Palabra} (h : u.Perm v) (z : Palabra) : Camino (z++u) (z++v) := by
  induction h generalizing z with
  | nil => exact corto (.refl _) (by omega)
  | cons b h ih => simpa using ih (z++[b])
  | swap a b w =>
    refine unir_caminos (rotar z (b::a::w)) ?_
    refine unir_caminos (par b a (w++z)) ?_
    exact rotar (a::b::w) z
  | trans a b ih ik => exact unir_caminos (ih z) (ik z)

theorem contar (j x : Nat) :
    (bits j x).count true=peso j x ∧ (bits j x).count false + peso j x=j := by
  induction j generalizing x with
  | zero => simp [bits,peso]
  | succ j ih =>
    have h := ih (T x)
    rcases (show x%2=0 ∨ x%2=1 by omega) with hp|hp <;>
      simp [bits,bit,hp,peso] <;> omega

theorem intervalo {u v : Palabra} {k : Nat} (h : u.Perm v)
    (hl : R u≤k) (hr : k≤R v) :
    ∃ x, 0<x ∧ x%3≠0 ∧ peso u.length x=u.count true ∧ R (bits u.length x)=k := by
  obtain ⟨w,hw,hk⟩ := (permutar h []).2 k hl hr
  rw [List.nil_append] at hw
  obtain ⟨n,hn,hu⟩ := realizar_bits w
  obtain ⟨t,ht⟩ := ajustar w.length n
  let x := n+2^w.length*t
  have hb : bits u.length x=w := by rw [hw.length_eq]; exact hu t
  exact ⟨x,by unfold x; omega,by unfold x; omega,
    by rw [←(contar _ _).1,hb,(List.perm_iff_count.mp hw) true],by rw [hb,hk]⟩

#print axioms permutar
#print axioms intervalo
end Camaleonas
