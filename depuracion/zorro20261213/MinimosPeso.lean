/- Las dos ramas dan el exponente mínimo sin tener que explorar
   todos los desplazamientos de cada índice. -/
import UmbralPeso
namespace MinimosPeso
open Salidas TresUnos EntradaDirecta FiltroPeso ClasePeso ContinuidadPeso
open UmbralPeso InduccionTresClases

def Regla (b : Nat) :=
    Real b (9*b+2) (plazo b) ∨ Real b (81*b+20) (plazo b)
def Todos (b d : Nat) := ∀ t, 0<t → Regla (b+2^d*t)

theorem equiv (a j : Nat) : Todos (k a) (15+j) ↔ Uniforme a j := by
  constructor
  · intro h t p
    have s := h t p
    rw [← periodo] at s
    exact s
  intro h t p
  rw [← periodo]
  exact h t p

theorem hereda {b d f : Nat} (l : d≤f) (s : Todos b d) : Todos b f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  intro t p
  rw [Nat.pow_add,Nat.mul_assoc]
  exact s (2^m*t) (Nat.mul_pos (Nat.pow_pos (by decide)) p)

def Fila (a j : Nat) := Dos a (j+1) ∧ ¬Dos a j
def Minimo (b d : Nat) := ∀ f, Todos b f ↔ d≤f

theorem minimo {a j : Nat} (h : j<384) (g : 32≤a) (l : Fila a j) :
    Minimo (k a) (16+j) := by
  have s := (equiv a (j+1)).mpr ((criterio (by omega) (Or.inl g)).mpr l.1)
  have v : ¬Todos (k a) (15+j) := fun u =>
    l.2 ((criterio (by omega) (Or.inl g)).mp ((equiv a j).mp u))
  intro f
  exact ⟨fun u => Nat.le_of_not_lt fun c => v (hereda (by omega) u),
    fun r => hereda (by omega) s⟩

def Lista (a j : Nat) := ∃ i ∈ List.range (j+1), Comun a i
instance (a i : Nat) : Decidable (Comun a i) := by unfold Comun Prueba; infer_instance
instance (a j : Nat) : Decidable (Lista a j) := by unfold Lista; infer_instance
instance (a j : Nat) : Decidable (Hay a j) := decidable_of_iff (Lista a j) (by
    unfold Lista Hay; simp only [List.mem_range,Nat.lt_succ_iff])
instance (a j : Nat) : Decidable (Dos a j) := by unfold Dos; infer_instance
instance (a j : Nat) : Decidable (Fila a j) := by unfold Fila; infer_instance

set_option maxRecDepth 7000
set_option maxHeartbeats 16000000

theorem primero : Minimo 12253269 42 :=
  minimo (a:=373) (j:=26) (by decide) (by decide) (by decide +kernel)
theorem segundo : Minimo 64125013 48 :=
  minimo (a:=1956) (j:=32) (by decide) (by decide) (by decide +kernel)
theorem tercero : Minimo 77363285 60 :=
  minimo (a:=2360) (j:=44) (by decide) (by decide) (by decide +kernel)
theorem cuarto : Minimo 98236501 71 :=
  minimo (a:=2997) (j:=55) (by decide) (by decide) (by decide +kernel)
theorem quinto : Minimo 119863381 60 :=
  minimo (a:=3657) (j:=44) (by decide) (by decide) (by decide +kernel)
theorem sexto : Minimo 132839509 47 :=
  minimo (a:=4053) (j:=31) (by decide) (by decide) (by decide +kernel)
theorem borde : Minimo 604731407530069 134 :=
  minimo (a:=18454937973) (j:=118) (by decide) (by decide) (by decide +kernel)

#print axioms equiv
#print axioms hereda
#print axioms minimo
#print axioms primero
#print axioms segundo
#print axioms tercero
#print axioms cuarto
#print axioms quinto
#print axioms sexto
#print axioms borde
end MinimosPeso
