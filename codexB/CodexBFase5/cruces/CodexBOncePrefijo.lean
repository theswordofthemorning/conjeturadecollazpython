import CodexBCincoPuertas

/- Codex B · Los padres con once impares. En los pasos 1 a 15
   se comparan tanto el valor inicial como la pendiente de T^d.
   Las dos salidas a la derecha que se permiten son exactas. -/
namespace CodexBOncePrefijo
open Salidas Reinicios CodexBArranque CodexBNudoDeV
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x r w z a i j k d n : ℕ}

def Rara (r d : ℕ) :=
  r%65536=47871 ∧ d=14 ∨ r%65536=53759 ∧ d=15
instance (r d : ℕ) : Decidable (Rara r d) := by unfold Rara;infer_instance

def pasoA (z a : ℕ) := 3^(z%2)*(a/2)

def vigila : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,r,_,z,a => decide (251≤z ∧ 91*z≤251*r ∧ 91*a≤251*589824 ∧
      z%3≠0 ∧ a%3=0)
  | k+1,r,d,z,a =>
    decide (a%54=0 ∧ ((z≤3*r ∧ a≤3*589824) ∨
      (z%54≠46 ∧ (z%54≠4 ∨ Rara r d)))) &&
      vigila k r (d+1) (T z) (pasoA z a)

def visto (r : ℕ) := if peso 16 r=11 then vigila 15 r 1 (T r) 884736 else true

theorem proximo (h : a%54=0) (t : ℕ) : T (z+a*t)=T z+pasoA z a*t := by
  have e := (alzar 1 z (a/2*t)).1
  rw [iterar,iterar,iterar,iterar,peso,peso,add_zero,←mul_assoc,
    show 2^1*(a/2)=a by omega,←mul_assoc] at e
  exact e

def Control (r x w d n : ℕ) :=
  (251 ≤ iterar n w ∧ 91*iterar n w≤251*x ∧ iterar n w%3≠0) ∧
  ∀ i, i<n → 3*x < iterar i w → (iterar i w%54=46 ∨ iterar i w%54=4) →
    iterar i w%54=4 ∧ Rara r (d+i)

theorem correcto (h : vigila k r d z a=true) (t : ℕ) :
    Control r (P r t) (z+a*t) d k := by
  induction k generalizing d z a with
  | zero =>
    rw [vigila,decide_eq_true_eq] at h
    refine ⟨?_,by omega⟩
    rw [iterar,P]
    have u := Nat.mul_le_mul_right t h.2.2.1
    have m : a*t%3=0 := by rw [Nat.mul_mod,h.2.2.2.2];simp
    rw [mul_assoc,mul_assoc] at u
    omega
  | succ k ih =>
    rw [vigila,Bool.and_eq_true,decide_eq_true_eq] at h
    have g := ih h.2
    rw [←proximo h.1.1] at g
    refine ⟨by rw [iterar];exact g.1,?_⟩
    rintro (_|i) l b c
    · rw [iterar,P] at b
      rw [iterar] at c ⊢
      have m : a*t%54=0 := by rw [Nat.mul_mod,h.1.1];simp
      rcases h.1.2 with e|e
      · have u := Nat.mul_le_mul_right t e.2
        rw [mul_assoc] at u
        omega
      exact ⟨by omega,by rw [add_zero];exact e.2.resolve_left (by omega)⟩
    rw [iterar] at b c ⊢
    rw [show d+(i+1)=d+1+i by omega]
    exact g.2 i (by omega) b c

theorem usa (p : En r x) (m : visto r=true) (v : peso 16 r=11) :
    (251 ≤ iterar 16 x ∧ 91*iterar 16 x≤251*x ∧ iterar 16 x%3≠0) ∧
    ∀ i, 0 < i → i<16 → 3*x < iterar i x → (iterar i x%54=46 ∨ iterar i x%54=4) →
      iterar i x%54=4 ∧ Rara r i := by
  rw [visto,ite_eq_left v] at m
  have c := correcto m (x/589824)
  have g : T (P r (x/589824))=T r+884736*(x/589824) := by
    have e := (alzar 1 r (294912*(x/589824))).1
    rw [iterar,iterar,iterar,iterar,peso,peso,add_zero,←mul_assoc,←mul_assoc,
      (rasgo (CodexBPadresAltos.todas p.1)).1] at e
    exact e
  rw [←g,←origen p] at c
  refine ⟨by rw [iterar];exact c.1,?_⟩
  rintro (_|i) l b
  · omega
  rw [iterar,add_comm i 1]
  exact c.2 _ (by omega)

end CodexBOncePrefijo
#print axioms CodexBOncePrefijo.proximo
#print axioms CodexBOncePrefijo.correcto
#print axioms CodexBOncePrefijo.usa
