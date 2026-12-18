/- Una arista representa un tramo completo dentro de la lista de un lado.
   Se cobra una por intermediario y nada por el visitante elegido final. -/
namespace GiroDestino

abbrev Rel := Nat → Nat → Prop
def Libre (R : Rel) : Rel := fun a b => R a b ∨ R b a
def Compara (R : Rel) := ∀ {a b c}, R a b → R a c → R b c ∨ R c b

inductive Pasos (R : Rel) : Nat → Nat → Nat → Prop
  | fin (a : Nat) : Pasos R 0 a a
  | mas {i a b c : Nat} : R a b → Pasos R i b c → Pasos R (i+1) a c

variable {R : Rel} {a b c i j k : Nat}

theorem juntar (h : Pasos R i a b) (g : Pasos R j b c) :
    Pasos R (i+j) a c := by
  induction h with
  | fin => simpa using g
  | mas h _ ih => rw [Nat.succ_add]; exact .mas h (ih g)

theorem delante (h : Pasos R i a b) : Pasos (Libre R) i a b := by
  induction h with
  | fin => exact .fin _
  | mas h _ ih => exact .mas (.inl h) ih

theorem volver (h : Pasos R i a b) : Pasos (Libre R) i b a := by
  induction h with
  | fin => exact .fin _
  | mas h _ ih => exact juntar ih (.mas (.inr h) (.fin _))

theorem acortar (u : Compara R) (f : R b a) (g : R b c) :
    Pasos (Libre R) 1 a c := .mas (u f g) (.fin _)

theorem desplazar (u : Compara R) (p : Pasos R i c b) (f : R c a) :
    ∃ l m z, l+m ≤ i+1 ∧ Pasos R l a z ∧ Pasos R m b z := by
  induction p with
  | fin => exact ⟨0,1,a,by decide,.fin _,.mas f (.fin _)⟩
  | @mas i c x b e r ih =>
    rcases u f e with t|t
    · exact ⟨i+1,0,b,by omega,.mas t r,.fin _⟩
    obtain ⟨l,m,z,h,d,g⟩ := ih t
    exact ⟨l,m,z,by omega,d,g⟩

theorem normal (u : Compara R) (h : Pasos (Libre R) k a b) :
    ∃ i j t, i+j ≤ k ∧ Pasos R i a t ∧ Pasos R j b t := by
  induction h with
  | fin a => exact ⟨0,0,a,by decide,.fin _,.fin _⟩
  | @mas k a c b f g ih =>
    obtain ⟨i,j,t,d,p,q⟩ := ih
    rcases f with f|f
    · exact ⟨i+1,j,t,by omega,.mas f p,q⟩
    obtain ⟨l,m,z,h,r,s⟩ := desplazar (R:=R) u p f
    exact ⟨l,j+m,z,by omega,r,juntar q s⟩

theorem umbral (u : Compara R) (sirve : Nat → Prop) :
    (∃ b n, sirve b ∧ n≤k ∧ Pasos (Libre R) n a b) ↔
    ∃ b i j t, sirve b ∧ i+j≤k ∧ Pasos R i a t ∧ Pasos R j b t := by
  constructor
  · rintro ⟨b,n,d,v,p⟩
    obtain ⟨i,j,t,h,r,s⟩ := normal (R:=R) u p
    exact ⟨b,i,j,t,d,by omega,r,s⟩
  rintro ⟨b,i,j,t,d,h,r,s⟩
  exact ⟨b,i+j,d,h,juntar (delante r) (volver s)⟩

#print axioms acortar
#print axioms umbral
end GiroDestino
