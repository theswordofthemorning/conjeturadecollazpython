import PrecioNatural

/- Últimas posiciones antes de una caída. No se acota la altura de
   excursiones, no se supone descenso y no se detiene T en 1. -/
namespace UltimosAltos
open Salidas Reinicios

def tramo (X z d : Nat) := ∀ i≤d, X≤iterar i z

theorem primera {X z d : Nat} (h : iterar d z<X) :
    ∃ t≤d, iterar t z<X ∧ ∀ j<t, X≤iterar j z := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases c : ∀ j<d, X≤iterar j z
    · exact ⟨d,Nat.le_refl _,h,c⟩
    simp only [Classical.not_forall,Nat.not_le] at c
    obtain ⟨j,hj,e⟩:=c
    obtain ⟨t,a,b⟩:=ih j hj e
    exact ⟨t,by omega,b⟩

theorem cola (X L z : Nat) :
    ∃ b : List Nat, b.length≤L ∧ ∀ d, tramo X z d →
      ¬tramo X (iterar d z) L → iterar d z∈b := by
  by_cases e : ∃ i, iterar i z<X
  · obtain ⟨i,u⟩:=e
    obtain ⟨t,_,cae,h⟩:=primera u
    refine ⟨(List.range L).map (fun r=>iterar (t-1-r) z),by simp,?_⟩
    intro d a c
    have f : d<t := Nat.lt_of_not_ge fun g=>Nat.not_lt_of_ge (a t g) cae
    unfold tramo at c
    simp only [Classical.not_forall,Nat.not_le] at c
    obtain ⟨j,q,b⟩:=c
    rw [←sumar] at b
    have p : t≤d+j := Nat.le_of_not_gt fun l=>Nat.not_lt_of_ge (h _ l) b
    exact List.mem_map.mpr ⟨t-1-d,List.mem_range.mpr (by omega),
      by rw [show t-1-(t-1-d)=d by omega]⟩
  refine ⟨[],by simp,?_⟩
  intro d _ b
  apply False.elim
  apply b
  intro i _
  rw [←sumar]
  exact Nat.le_of_not_gt (fun c=>e ⟨_,c⟩)

theorem union (X L : Nat) (origenes : List Nat) :
    ∃ b : List Nat, b.length≤origenes.length*L ∧
      ∀ z∈origenes, ∀ d, tramo X z d →
        ¬tramo X (iterar d z) L → iterar d z∈b := by
  induction origenes with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons z zs ih =>
    obtain ⟨b,p,q⟩:=ih
    obtain ⟨l,f,g⟩:=cola X L z
    refine ⟨l++b,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    intro a h d r e
    rcases List.mem_cons.mp h with u|u
    · subst a
      exact List.mem_append.mpr (Or.inl (g _ r e))
    exact List.mem_append.mpr (Or.inr (q _ u _ r e))

theorem ultimos {X L : Nat} {origenes destinos largos : List Nat}
    (h : destinos.Nodup)
    (ap : ∀ v∈destinos, ∃ z∈origenes, ∃ d, tramo X z d ∧ iterar d z=v)
    (si : ∀ v∈destinos, tramo X v L → v∈largos) :
    destinos.length ≤ largos.length + origenes.length*L := by
  obtain ⟨b,p,q⟩:=union X L origenes
  apply Nat.le_trans _ (Nat.add_le_add_left p largos.length)
  rw [←List.length_append]
  refine FranjaPalabras.inyectar destinos _ id h ?_ (fun _ _ _ _ e=>e)
  intro v hv
  apply List.mem_append.mpr
  by_cases r : tramo X v L
  · exact Or.inl (si _ hv r)
  obtain ⟨z,a,d,c,e⟩:=ap _ hv
  subst v
  exact Or.inr (q _ a _ c r)

theorem techo {X C z i : Nat} (p : 0<X) (b : 0<C)
    (r : z≤C*X) (h : i≤X)
    (a : ∀ j<i, 0<j → X≤iterar j z) :
    2^i*iterar i z ≤ 3^peso i z*(z+C*i) := by
  induction i with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have m:=ih (by omega) (fun j l=>a j (by omega))
    have q : 2^i ≤ 3^peso i z*(3*C) := by
      by_cases e : i=0
      · subst i
        rw [Nat.pow_zero]
        exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) b)
      apply Nat.le_of_mul_le_mul_right _ p
      apply Nat.le_trans (Nat.mul_le_mul_left _ (a i (by omega) (by omega)))
      apply Nat.le_trans m
      rw [Nat.mul_assoc, Nat.mul_assoc 3]
      have :=Nat.mul_le_mul_left C (by omega : i≤X)
      exact Nat.mul_le_mul_left _ (by omega)
    rw [sumar,IntervaloVisita.suma,Nat.pow_succ,Nat.mul_assoc,Nat.mul_succ C]
    simp only [iterar,peso,Nat.add_zero]
    rcases Nat.mod_two_eq_zero_or_one (iterar i z) with e|e
    · have f : 2*T (iterar i z)=iterar i z := by unfold T; split <;> omega
      rw [e,Nat.add_zero,f]
      exact Nat.le_trans m (Nat.mul_le_mul_left _ (by omega))
    have f : 2*T (iterar i z)=3*iterar i z+1 := by unfold T; split <;> omega
    rw [e,f,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^i) 3,
        Nat.pow_succ',←Nat.add_assoc z,Nat.mul_add _ (z+C*i),
        Nat.mul_assoc 3, Nat.mul_assoc 3, Nat.mul_left_comm 3 (3^peso i z) C]
    exact Nat.add_le_add (Nat.mul_le_mul_left 3 m) q

theorem proporcion {X C z i : Nat} (p : 0<X) (b : 0<C)
    (r : z≤C*X) (h : i≤X)
    (a : ∀ j≤i, 0<j → X≤iterar j z) :
    2^i ≤ 3^peso i z*(2*C) := by
  by_cases e : i=0
  · subst i
    rw [Nat.pow_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (by decide) b)
  apply Nat.le_of_mul_le_mul_right _ p
  apply Nat.le_trans (Nat.mul_le_mul_left _ (a i (by omega) (by omega)))
  apply Nat.le_trans (techo p b r h (fun j l=>a j (by omega)))
  rw [Nat.mul_assoc, Nat.mul_assoc 2]
  have :=Nat.mul_le_mul_left C h
  exact Nat.mul_le_mul_left _ (by omega)

#print axioms ultimos
#print axioms techo
#print axioms proporcion

end UltimosAltos
