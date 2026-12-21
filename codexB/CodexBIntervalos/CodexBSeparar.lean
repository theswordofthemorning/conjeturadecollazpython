import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Codex B. Las pérdidas grandes consumen una suma cúbica acotada.
   Entre dos ajustes pequeños de precisiones próximas sube el precio. -/
namespace CodexBSeparar

theorem banda {e h : ℕ} (p : e≤2^h) : e^3≤(3^h)^2 := by
  calc
    e^3 ≤ (2^h)^3 := Nat.pow_le_pow_left p 3
    _ = (2^3)^h := by rw [←pow_mul,mul_comm,pow_mul]
    _ ≤ (3^2)^h := Nat.pow_le_pow_left (by decide) h
    _ = (3^h)^2 := by rw [←pow_mul,mul_comm,pow_mul]

theorem gasto {e d Z C R : ℚ} (p : 0<d) (t : 0<Z)
    (c : 0<C) (b : e^3 ≤ d^2) (h : C ≤ R*d*Z) :
    C*Z^2*(e/(d*Z))^3 ≤ R := by
  have a:=mul_le_mul_of_nonneg_left b c.le
  have g:=mul_le_mul_of_nonneg_right h (sq_nonneg d)
  field_simp
  nlinarith

theorem corto {s t p q C u : ℚ}
    (a : p≤q) (b : p≤s) (c : q≤t)
    (e : s-p≤C*u/2) (f : t-q≤C*u/2)
    (w : C*u≤s-t ∨ C*u≤t-s) (z : 0<C*u) :
    C*u/2 ≤ q-p := by
  rcases w with w|w <;> linarith

structure Buena where
    u : ℕ
    p : ℚ

def admite (L : ℕ) (E : ℚ) (x y : Buena) :=
  x.u<y.u ∧ x.p≤y.p ∧ (y.u≤x.u+L → E≤y.p-x.p)

theorem recuento {L : ℕ} {E : ℚ} (e : 0<E) (x : Buena) (s : List Buena)
    (h : ∀ i, ∀ a b, (x::s)[i]?=some a → (x::s)[i+1]?=some b → admite L E a b)
    {M : ℕ} {P : ℚ} (v : ∀ y ∈ x::s, y.u≤M ∧ y.p≤P) :
    (s.length:ℚ)≤((M:ℚ)-x.u)/((L:ℚ)+1)+(P-x.p)/E := by
  induction s generalizing x with
  | nil =>
    have z:=v x (by simp)
    have m : (x.u:ℚ)≤M := by exact_mod_cast z.1
    simp only [List.length_nil,Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr m) (by positivity))
      (div_nonneg (sub_nonneg.mpr z.2) e.le)
  | cons y s ih =>
    have q:=ih y (fun i a b g k=>h (i+1) a b g k) (fun z m=>v z (List.mem_cons_of_mem x m))
    obtain ⟨i,j,g⟩:=h 0 x y rfl rfl
    have z : (x.u:ℚ)≤y.u := by exact_mod_cast i.le
    have d : 0<(L:ℚ)+1 := by positivity
    have a : 1 ≤ ((y.u:ℚ)-x.u)/((L:ℚ)+1) + (y.p-x.p)/E := by
      by_cases k : y.u≤x.u+L
      · have r : 1 ≤ (y.p-x.p)/E := (one_le_div e).mpr (g k)
        exact le_add_of_nonneg_of_le (div_nonneg (sub_nonneg.mpr z) d.le) r
      have w : (x.u:ℚ)+L+1≤y.u := by exact_mod_cast (show x.u+L+1≤y.u by omega)
      apply le_add_of_le_of_nonneg _ (div_nonneg (sub_nonneg.mpr j) e.le)
      exact (one_le_div d).mpr (by linarith)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    have r:=add_le_add q a
    simp only [sub_div] at r ⊢
    linarith

#print axioms banda
#print axioms gasto
#print axioms corto
#print axioms recuento
end CodexBSeparar
