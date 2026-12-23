import CodexBDenominadorComun
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Codex B · Combinaciones con coeficientes naturales de las
   potencias de -x y -72/x. Evaluadas en -1 son no negativas.
   El 72 es múltiplo común de los tres extremos 8, 9 y 12. -/
namespace CodexBFormasSimultaneas
abbrev Funcion := ℝ → ℝ
def a (k : ℕ) (x : ℝ) := (-x)^k
noncomputable def b (k : ℕ) (x : ℝ) := (-(72:ℝ)/x)^k
inductive Forma (D : ℕ) : Funcion → Prop
  | izq {k : ℕ} : k≤D → Forma D (a k)
  | der {k : ℕ} : k≤D → Forma D (b k)
  | mas {f g} : Forma D f → Forma D g → Forma D (fun x=>f x+g x)
  | vez {f} (n : ℕ) : Forma D f → Forma D (fun x=>(n:ℝ)*f x)
  | igual {f g} : Forma D f → (∀ x : ℝ, x≠0 → f x=g x) → Forma D g
variable {f g : Funcion} {D K i j k : ℕ}
set_option maxHeartbeats 570000

theorem invierte (l : i≤D) (t : j≤K) : Forma (D+K) (fun x=>a i x*b j x) := by
  have eq (x : ℝ) (z : x≠0) : (-x)*(-72/x)=72 := by field_simp
  rcases le_total i j with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    refine .igual (.vez (72^i) (.der (show k≤D+K by omega))) ?_
    intro x z
    simp only [a,b,Nat.cast_pow,Nat.cast_ofNat,pow_add,←mul_assoc,←mul_pow,eq x z]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine .igual (.vez (72^j) (.izq (show k≤D+K by omega))) ?_
  intro x z
  rw [a,a,b,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_right_comm,←mul_pow,eq x z]

theorem derecha (l : i≤D) (p : Forma K f) :
    Forma (D+K) (fun x=>a i x*f x) ∧ Forma (D+K) (fun x=>b i x*f x) := by
  induction p with
  | @izq k h =>
    exact ⟨.igual (.izq (Nat.add_le_add l h)) (fun x _=>pow_add _ _ _),
      .igual (by rw [add_comm D K];exact invierte h l) (fun _ _=>mul_comm _ _)⟩
  | der h =>
    exact ⟨invierte l h,.igual (.der (Nat.add_le_add l h)) (fun x _=>pow_add _ _ _)⟩
  | mas _ _ u v =>
    exact ⟨.igual (.mas u.1 v.1) (fun _ _=>(mul_add _ _ _).symm),
      .igual (.mas u.2 v.2) (fun _ _=>(mul_add _ _ _).symm)⟩
  | vez n _ u =>
    exact ⟨.igual (.vez n u.1) (fun _ _=>mul_left_comm _ _ _),
      .igual (.vez n u.2) (fun _ _=>mul_left_comm _ _ _)⟩
  | igual _ e u =>
    exact ⟨.igual u.1 (fun x z=>by rw [e x z]),.igual u.2 (fun x z=>by rw [e x z])⟩

theorem producto (p : Forma D f) (q : Forma K g) :
    Forma (D+K) (fun x=>f x*g x) := by
  induction p with
  | izq h => exact (derecha h q).1
  | der h => exact (derecha h q).2
  | mas _ _ u v => exact .igual (.mas u v) (fun _ _=>(add_mul _ _ _).symm)
  | vez n _ u => exact .igual (.vez n u) (fun _ _=>(mul_assoc _ _ _).symm)
  | igual _ e u => exact .igual u (fun x z=>by rw [e x z])

theorem potencia (p : Forma D f) (k : ℕ) : Forma (D*k) (fun x=>f x^k) := by
  induction k with
  | zero => exact .igual (.izq (Nat.zero_le _)) (fun _ _=>by simp [a])
  | succ k h =>
    rw [Nat.mul_succ]
    exact .igual (producto h p) (fun x _=>(pow_succ _ _).symm)

end CodexBFormasSimultaneas
#print axioms CodexBFormasSimultaneas.invierte
#print axioms CodexBFormasSimultaneas.producto
#print axioms CodexBFormasSimultaneas.potencia
