import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Basic

/- Codex B · Teorema para una función cualquiera. No usa Collatz,
   densidades, aritmética de los viajeros ni hipótesis de terminación. -/
namespace CodexBDosRepresentantes
open Function
open scoped Classical
universe u
variable {X : Type u} {f : X → X} {S : X → Prop} {a b c v w : X} {i j : ℕ}

def Llega (f : X → X) (x y : X) := ∃ n : ℕ, f^[n] x=y
def Coincide (f : X → X) (x y : X) := ∃ t, Llega f x t ∧ Llega f y t
def Comun (f : X → X) (S : X → Prop) (t : X) := ∀ x, S x → Llega f x t
def Resume (f : X → X) (S : X → Prop) (v : X) :=
  ∀ t, Llega f v t ↔ Comun f S t
def Pareja (f : X → X) (S : X → Prop) (a b : X) :=
  ∀ t, Comun f S t ↔ Llega f a t ∧ Llega f b t
def Junta (f : X → X) (a b v : X) :=
  ∀ t, Llega f v t ↔ Llega f a t ∧ Llega f b t

theorem aqui (f : X → X) (a : X) : Llega f a a := ⟨0,rfl⟩

theorem Llega.trans (h : Llega f a b) (g : Llega f b c) : Llega f a c := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,t⟩ := g
  exact ⟨j+i,by rw [iterate_add_apply,e,t]⟩

theorem avanza (f : X → X) (a : X) (l : i≤j) : Llega f (f^[i] a) (f^[j] a) :=
  ⟨j-i,by rw [←iterate_add_apply,Nat.sub_add_cancel l]⟩

theorem Comun.sigue (g : Comun f S a) (h : Llega f a b) : Comun f S b :=
  fun _ t=>(g _ t).trans h

/-- El primer punto común al recorrer desde a conserva exactamente
    los futuros comunes. Un testigo que aún faltaba un paso antes, o
    el propio a en fecha cero, permite recuperar ese mismo conjunto. -/
theorem reduce (ha : S a) (q : ∃ t, Comun f S t) :
    ∃ d : ℕ, Resume f S (f^[d] a) ∧
      (∀ i<d, ¬Comun f S (f^[i] a)) ∧
      ∃ b, S b ∧ Pareja f S a b ∧ Junta f a b (f^[d] a) ∧
        (∀ i<d, ¬Llega f b (f^[i] a)) := by
  have p : ∃ d, Comun f S (f^[d] a) := by
    obtain ⟨t,h⟩ := q
    obtain ⟨n,e⟩ := h a ha
    exact ⟨n,by rwa [e]⟩
  let d := Nat.find p
  have h : Comun f S (f^[d] a) := Nat.find_spec p
  have r (i : ℕ) (l : i<d) : ¬Comun f S (f^[i] a) := Nat.find_min p l
  have u : ∃ b, S b ∧ ∀ i<d, ¬Llega f b (f^[i] a) := by
    by_cases z : d=0
    · exact ⟨a,ha,fun i l=>(Nat.not_lt_zero i (z ▸ l)).elim⟩
    have e : ∃ b, S b ∧ ¬Llega f b (f^[d-1] a) := by
      by_contra g
      apply r _ (Nat.sub_lt (Nat.pos_of_ne_zero z) (by decide : 0<1))
      exact fun x b=>Classical.byContradiction fun t=>g ⟨x,b,t⟩
    obtain ⟨b,k,t⟩ := e
    exact ⟨b,k,fun i l g=>t (g.trans (avanza _ _ (Nat.le_sub_one_of_lt l)))⟩
  obtain ⟨b,k,t⟩ := u
  have m : Pareja f S a b := by
    intro y
    refine ⟨fun l=>⟨l a ha,l b k⟩,?_⟩
    rintro ⟨⟨i,rfl⟩,e⟩
    exact h.sigue (avanza _ _ (Nat.le_of_not_lt fun l=>t _ l e))
  have f1 : Resume f S (f^[d] a) := by
    intro y
    refine ⟨fun l=>h.sigue l,fun g=>?_⟩
    obtain ⟨i,rfl⟩ := g a ha
    exact avanza _ _ (Nat.find_min' p g)
  exact ⟨d,f1,r,b,k,m,fun y=>(f1 y).trans (m y),t⟩

theorem junta (e : Coincide f a b) : ∃ v, Junta f a b v := by
  obtain ⟨t,c,d⟩ := e
  have h : Comun f (fun x=>x=a ∨ x=b) t :=
    fun _ g=>g.elim (fun e=>e.symm ▸ c) (fun e=>e.symm ▸ d)
  obtain ⟨i,r,_⟩ := reduce (a:=a) (.inl rfl) ⟨t,h⟩
  refine ⟨_,fun w=>(r w).trans ?_⟩
  exact ⟨fun g=>⟨g _ (.inl rfl),g _ (.inr rfl)⟩,
    fun g _ e=>e.elim (fun p=>p.symm ▸ g.1) (fun p=>p.symm ▸ g.2)⟩

theorem asocia (p : Junta f a b v) (q : Junta f b c w) (z : X) :
    Junta f v c z ↔ Junta f a w z := by
  unfold Junta
  exact forall_congr' fun t=>by rw [p t,q t,and_assoc]

theorem uni (p : Resume f S v) (q : Resume f S w) :
    Llega f v w ∧ Llega f w v :=
  ⟨(p w).mpr ((q w).mp (aqui _ _)),(q v).mpr ((p v).mp (aqui _ _))⟩

end CodexBDosRepresentantes
#print axioms CodexBDosRepresentantes.reduce
#print axioms CodexBDosRepresentantes.junta
#print axioms CodexBDosRepresentantes.asocia
#print axioms CodexBDosRepresentantes.uni
