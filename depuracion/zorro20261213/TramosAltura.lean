/- Una vez fijado un camino simple, las posiciones que cubre un lado
   de una vez forman intervalos. C admite tramos vacíos para poder parar.
   El paso al camino simple en el grafo se demuestra en la ficha. -/
namespace TramosAltura

def Regla (C : Nat → Nat → Prop) (f : Nat → Nat) (l : Nat) :=
  (∀ a, a≤l → a≤f a ∧ f a≤l ∧ C a (f a)) ∧
  (∀ a b, a≤b → b≤l → C a b → b≤f a) ∧
  (∀ a b c d, a≤b → b≤c → c≤d → d≤l → C a d → C b c)

def extremo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f (extremo f n)

inductive Cubrir (C : Nat → Nat → Prop) (l : Nat) : Nat → Nat → Prop where
  | inicio : Cubrir C l 0 0
  | paso {n a b : Nat} : Cubrir C l n a → a≤b → b≤l → C a b → Cubrir C l (n+1) b

variable {C : Nat → Nat → Prop} {f : Nat → Nat} {l a b n : Nat}

theorem creciente (r : Regla C f l) (u : a≤b) (v : b≤l) : f a≤f b := by
  have e := r.1 a (by omega)
  have w := r.1 b v
  by_cases h : b≤f a
  · exact r.2.1 b (f a) h e.2.1 (r.2.2 a b (f a) (f a) u h (Nat.le_refl _) e.2.1 e.2.2)
  omega

theorem alcanza (r : Regla C f l) (k : Nat) :
    extremo f k≤l ∧ Cubrir C l k (extremo f k) := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,.inicio⟩
  | succ k ih =>
    have h := r.1 _ ih.1
    exact ⟨h.2.1,.paso ih.2 h.1 h.2.1 h.2.2⟩

theorem maximo (r : Regla C f l) (w : Cubrir C l n a) : a≤extremo f n := by
  induction w with
  | inicio => exact Nat.le_refl _
  | @paso k a b _ p q h ih =>
    exact Nat.le_trans (r.2.1 a b p q h) (creciente r ih (alcanza r k).1)

theorem exacto (r : Regla C f l) : Cubrir C l n l ↔ extremo f n=l := by
  have u := alcanza r n
  exact ⟨fun w => Nat.le_antisymm u.1 (maximo r w),fun h => h ▸ u.2⟩

end TramosAltura
#print axioms TramosAltura.creciente
#print axioms TramosAltura.alcanza
#print axioms TramosAltura.maximo
#print axioms TramosAltura.exacto
