import CodexBCorteCatorce

/- Codex B · La fila identifica el residuo ternario intermedio
   y la columna identifica el del extremo. La tabla elige un
   único padre que permite dividir en dos el enlace regular. -/
namespace CodexBDoceIntermedios
open Salidas Reinicios CodexBArranque CodexBCorteCatorce CodexBNudoDeV
open CodexBUltimoBrazo CodexBCincoPuertas
variable {a b m s y : ℕ}

def fila (a : ℕ) := a=0 ∨ a=1 ∨ a=3 ∨ a=7
def columna (b : ℕ) := b=1 ∨ b=3 ∨ b=7
instance (a : ℕ) : Decidable (fila a) := by unfold fila;infer_instance
instance (a : ℕ) : Decidable (columna a) := by unfold columna;infer_instance

def intermedio (a b : ℕ) :=
  if a=0 then (if b=1 then 47871 else if b=3 then 46719 else 166527)
  else if a=1 then (if b=1 then 310015 else if b=3 then 308863 else 428671)
  else if a=3 then (if b=1 then 244479 else if b=3 then 243327 else 363135)
  else (if b=1 then 113407 else if b=3 then 112255 else 232063)

def sirve (a b m : ℕ) := m∈QuinceMenos.pendientes ∧ m%9=a ∧
  Envia m b ∧ tritos m=9 ∧ iterar 2 m%4096=puerta b

instance (a b m : ℕ) : Decidable (sirve a b m) := by unfold sirve;infer_instance

set_option maxRecDepth 44000 in
set_option maxHeartbeats 120000000 in
theorem todos (h : fila a) (e : columna b) : sirve a b (intermedio a b) := by
  rcases h with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;> decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
theorem datos (p : fila a) (q : columna (s%9)) :
    let m := intermedio a (s%9)
    Padre m ∧ m%9=a ∧ Envia m (s%9) ∧ tritos m=9 ∧ iterar 2 m%4096=puerta s := by
  have f : puerta (s%9)=puerta s := by simp only [puerta,Nat.mod_mod]
  have h := todos p q
  unfold sirve at h
  rw [f] at h
  exact h

theorem dos (p : En m y) (e : iterar 2 m%4096=puerta s) : iterar 2 y%4096=puerta s := by
  have h : y=m+2^2*(4096*(36*(y/589824))) := by
    have f := origen p
    rw [P] at f
    omega
  rw [h,(alzar _ _ _).1,mul_left_comm (3^_) 4096,Nat.add_mul_mod_self_left,e]

end CodexBDoceIntermedios
#print axioms CodexBDoceIntermedios.todos
#print axioms CodexBDoceIntermedios.datos
#print axioms CodexBDoceIntermedios.dos
