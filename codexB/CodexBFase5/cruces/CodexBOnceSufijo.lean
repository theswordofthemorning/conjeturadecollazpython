import CodexBOncePrefijo

/- Codex B · Se abre un bit de g por nivel. Una hoja certifica
   todos los g de su progresión. La comparación 251·salida ≤ 273·g
   excluye a un viajero mayor, ya que 91·g ≤ 251·x. -/
namespace CodexBOnceSufijo
open Salidas Reinicios
attribute [local irreducible] T iterar peso
variable {g b z a n k c : ℕ}

def impide (z a c : ℕ) :=
  (a%3=0 ∧ z%3≠c%3) ∨ (a%9=0 ∧ z%9≠c%9) ∨ (a%27=0 ∧ z%27≠c%27)
instance (z a c : ℕ) : Decidable (impide z a c) := by unfold impide;infer_instance

def acepta (k g b z a : ℕ) :=
  (251*z≤273*g ∧ 251*a≤273*b) ∨
    ((impide z a 19 ∨ (k=0 ∧ g%4096=1983 ∧ b%4096=0)) ∧
    (impide z a 4 ∨ ((z+9*g)%27=4 ∧ (a+9*b)%27=0) ∨
      (k=0 ∧ g%4096=1215 ∧ b%4096=0)))
instance (k g b z a : ℕ) : Decidable (acepta k g b z a) := by unfold acepta;infer_instance

def recorre : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,g,b,z,a => decide (acepta 0 g b z a)
  | k+1,g,b,z,a => decide (acepta (k+1) g b z a) &&
    (recorre k g (2*b) (T z) (3^(z%2)*a) &&
     recorre k (g+b) (2*b) (T (z+a)) (3^((z+a)%2)*a))

theorem impide_todo (h : impide z a c) (t : ℕ) : (z+a*t)%27≠c%27 := by
  rcases h with l|l|l
  · have m : a*t%3=0 := by rw [Nat.mul_mod,l.1];simp
    omega
  · have m : a*t%9=0 := by rw [Nat.mul_mod,l.1];simp
    omega
  have m : a*t%27=0 := by rw [Nat.mul_mod,l.1];simp
  omega

def Unica (i k g z : ℕ) :=
  g%3≠0 → 273*g<251*z → (z%27=19 ∨ z%27=4) →
    i=k ∧ ((z%27=19 ∧ g%4096=1983) ∨ (z%27=4 ∧ g%4096=1215))

theorem aqui (h : acepta k g b z a) (t : ℕ) : Unica 0 k (g+b*t) (z+a*t) := by
  intro u v l
  rcases h with m|m
  · have e := Nat.mul_le_mul_right t m.2
    rw [mul_assoc,mul_assoc] at e
    omega
  have d (q : b%4096=0) : (g+b*t)%4096=g%4096 := by
    rw [Nat.add_mod,Nat.mul_mod,q];simp
  rcases l with p|p
  · rcases m.1 with e|⟨e,f,s⟩
    · exact (impide_todo e t p).elim
    exact ⟨e.symm,.inl ⟨p,(d s).trans f⟩⟩
  rcases m.2 with e|e|⟨e,f,s⟩
  · exact (impide_todo e t p).elim
  · have r : ((a+9*b)*t)%27=0 := by rw [Nat.mul_mod,e.2];simp
    rw [add_mul,mul_assoc] at r
    omega
  exact ⟨e.symm,.inr ⟨p,(d s).trans f⟩⟩

theorem proximo (z a t : ℕ) : T (z+a*(2*t))=T z+3^(z%2)*a*t := by
  have m := (alzar 1 z (a*t)).1
  rw [iterar,iterar,iterar,iterar,peso,peso,add_zero,pow_one,mul_left_comm 2,←mul_assoc (3^_)] at m
  exact m

theorem correcto (h : recorre k g b z a=true) (t i : ℕ) (l : i≤k) :
    Unica i k (g+b*t) (iterar i (z+a*t)) := by
  induction k generalizing g b z a t i with
  | zero =>
    rw [recorre,decide_eq_true_eq] at h
    rw [show i=0 by omega,iterar]
    exact aqui h _
  | succ k ih =>
    rw [recorre,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
    cases i with
    | zero => rw [iterar];exact aqui h.1 _
    | succ i =>
      have f (x y : ℕ) (p : Unica i k x y) : Unica (i+1) (k+1) x y := by
        intro u v c
        have e := p u v c
        exact ⟨congrArg Nat.succ e.1,e.2⟩
      rw [iterar]
      rcases show t=2*(t/2) ∨ t=1+2*(t/2) by omega with e|e
      · rw [e,proximo,show g+b*(2*(t/2))=g+2*b*(t/2) by ring]
        exact f _ _ (ih h.2.1 _ _ (by omega))
      rw [e,show z+a*(1+2*(t/2))=z+a+a*(2*(t/2)) by ring,
        proximo,show g+b*(1+2*(t/2))=g+b+2*b*(t/2) by ring]
      exact f _ _ (ih h.2.2 _ _ (by omega))

end CodexBOnceSufijo
#print axioms CodexBOnceSufijo.impide_todo
#print axioms CodexBOnceSufijo.aqui
#print axioms CodexBOnceSufijo.correcto
