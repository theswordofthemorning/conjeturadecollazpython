import CodexBConteoUniforme

/- Codex B · Una aproximación periódica común a cualquier pregunta
   que se conserve al copiar la vuelta. Se admiten períodos exactos. -/
namespace CodexBPeriodicas
open Finset CodexBFila CodexBProgresionCopia CodexBConteoUniforme CodexBRecorrido
variable {k x y N M' u v : ℕ} {P Q : ℕ → Prop}

def Respeta (P : ℕ → Prop) := ∀ x y, Admite x → Replica x y → (P x ↔ P y)
def Pregunta (P : ℕ → Prop) (x : ℕ) := Admite x ∧ P x
def Perfil (P : ℕ → Prop) (k x : ℕ) :=
  ∃ z, Estable k z ∧ P z ∧ z ≡ x [MOD M k]
def Periodica (Q : ℕ → Prop) (m : ℕ) := ∀ x y, x ≡ y [MOD m] → (Q x ↔ Q y)
def Cerca (m n e : ℕ) := m≤n+e ∧ n≤m+e

open Classical in
noncomputable def cuenta (Q : ℕ → Prop) (n : ℕ) := ((range n).filter Q).card

theorem perfil (P : ℕ → Prop) (k : ℕ) : Periodica (Perfil P k) (M k) := by
  intro x y t
  exact ⟨fun ⟨z,a,b,q⟩=>⟨z,a,b,q.trans t⟩,fun ⟨z,a,b,q⟩=>⟨z,a,b,q.trans t.symm⟩⟩

theorem sube (p : Respeta P) (a : Estable k x) (q : x ≡ y [MOD M k]) (l : x≤y) :
    Admite y ∧ (P x ↔ P y) := by
  obtain ⟨t,w⟩ := (Nat.modEq_iff_dvd' l).mp q
  have f : Replica x (x+M k*t) := copia a t
  rw [←w,Nat.add_sub_of_le l] at f
  exact ⟨(periodo f a.1 0).1,p x y a.1 f⟩

theorem acordes (p : Respeta P) (a : Estable k x) :
    Perfil P k x ↔ P x := by
  refine ⟨?_,fun h=>⟨x,a,h,Nat.ModEq.refl _⟩⟩
  rintro ⟨z,q,f,w⟩
  rcases le_total x z with l|l
  · exact (sube p a w.symm l).2.mpr f
  exact (sube p q w l).2.mp f

theorem coincide (l : 0<k) (p : Respeta P) (a : ¬(Admite x ∧ ¬Estable k x)) :
    Perfil P k x ↔ Pregunta P x := by
  by_cases m : Admite x
  · rw [acordes p (show Estable k x from of_not_not (fun e=>a ⟨m,e⟩))]
    exact ⟨fun f=>⟨m,f⟩,fun e=>e.2⟩
  refine ⟨?_,fun e=>False.elim (m e.1)⟩
  rintro ⟨z,q,_,v⟩
  have d := (Nat.ModEq.of_dvd (show 2∣M k from dvd_trans (by decide : 2∣6) (seis l)) v)
  have t := (Nat.ModEq.of_dvd (show 3∣M k from dvd_trans (by decide : 3∣6) (seis l)) v)
  change z%2=x%2 at d
  change z%3=x%3 at t
  exact False.elim (m ⟨d.symm.trans q.1.1,fun g=>q.1.2 (t.trans g)⟩)

theorem menor (Q : ℕ → Prop) (N : ℕ) : cuenta Q N≤N := by
  classical
  exact (card_filter_le _ _).trans (by simp)

theorem repite (p : Periodica Q M') (r t : ℕ) :
    cuenta Q (r+M'*t)=cuenta Q r + cuenta Q M'*t := by
  classical
  have suma (a b : ℕ) : cuenta Q (M'*a+b) = cuenta Q (M'*a)+cuenta Q b := by
    unfold cuenta
    simp only [card_filter,sum_range_add]
    congr 1
    apply sum_congr rfl
    intro z _
    have h : M'*a+z ≡ z [MOD M'] := Nat.mul_add_mod _ _ _
    simp only [p _ _ h]
  have misma : cuenta Q (M'*t)=cuenta Q M'*t := by
    induction t with
    | zero => simp [cuenta]
    | succ t ih => rw [Nat.mul_succ,suma,ih,Nat.mul_succ]
  rw [add_comm,suma,misma,add_comm]

end CodexBPeriodicas
#print axioms CodexBPeriodicas.acordes
#print axioms CodexBPeriodicas.coincide
#print axioms CodexBPeriodicas.repite
