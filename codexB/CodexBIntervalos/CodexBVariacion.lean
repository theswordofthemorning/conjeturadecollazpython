import Reinicios
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Codex B. Una unidad de la pendiente inversa por paso de cualquier paridad. -/
namespace CodexBVariacion
open Salidas Reinicios

def inversa (i y : ℕ) : ℚ := 2^i/3^peso i y
def potencial (i y : ℕ) : ℚ := (4*(iterar i y:ℚ)+1)*inversa i y
def precio (i y : ℕ) : ℚ := (iterar i y:ℚ)*inversa i y

theorem paso (v : ℕ) :
    2*(4*T v+1)=3^(v%2)*(4*v+2) ∧ 3^(v%2)*v≤2*T v := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one v with h|h <;> rw [h] <;> simp <;> omega

theorem salto (n x : ℕ) :
    peso (n+1) x=peso n x+iterar n x%2 := by
  induction n generalizing x with
  | zero => simp [iterar,peso]
  | succ n ih =>
    rw [peso,ih,peso,abrir n x,Nat.add_assoc]

theorem exacta (n x : ℕ) :
    potencial (n+1) x=potencial n x+inversa n x := by
  have h : (2:ℚ)*(4*(T (iterar n x):ℚ)+1)=3^(iterar n x%2)*(4*(iterar n x:ℚ)+2) := by
    exact_mod_cast (paso (iterar n x)).1
  unfold potencial inversa
  rw [salto,sumar,show iterar 1 (iterar n x)=T (iterar n x) by rfl,pow_succ,pow_add]
  field_simp
  linear_combination h

theorem aumenta (n x : ℕ) : precio n x≤precio (n+1) x := by
  have h : (3:ℚ)^(iterar n x%2)*(iterar n x:ℚ)≤2*(T (iterar n x):ℚ) := by
    exact_mod_cast (paso (iterar n x)).2
  unfold precio inversa
  rw [salto,sumar,show iterar 1 (iterar n x)=T (iterar n x) by rfl,pow_succ,pow_add]
  field_simp
  linarith

def total (x : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => total x n+inversa n x

theorem telescopio (n x : ℕ) : potencial n x=potencial 0 x+total x n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [exacta,ih,total,add_assoc]

theorem techo {n x : ℕ} {C : ℚ}
    (c : ((iterar n x:ℚ)+1)*inversa n x<2*C) :
    total x (n+1)<8*C := by
  have p : 0<potencial 0 x := by unfold potencial inversa; positivity
  have t : 0<inversa n x := by unfold inversa; positivity
  have g:=telescopio (n+1) x
  rw [exacta] at g
  unfold potencial at *
  linarith

#print axioms paso
#print axioms exacta
#print axioms aumenta
#print axioms telescopio
#print axioms techo
end CodexBVariacion
