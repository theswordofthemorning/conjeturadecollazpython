/- Fecha de primera llegada al valor común. Los costes se suman en ℤ. -/
import Salidas
namespace RelojRelevo
open Salidas

def Z (n : Nat) := 27*n+20
def W (n : Nat) := 18*n+13

def Primero (n a k : Nat) : Prop :=
  iterar k a = Z n ∧ ∀ j, j < k → iterar j a ≠ Z n

variable {n a b k : Nat}

theorem antes (h : a ≠ Z n) (p : Primero n (T a) k) :
    Primero n a (k+1) := by
  refine ⟨p.1, ?_⟩
  rintro (_ | j) hj
  · exact h
  · exact p.2 j (by omega)

theorem despues (h : a ≠ Z n) (p : Primero n a k) :
    ∃ l, k = l+1 ∧ Primero n (T a) l := by
  cases k with
  | zero => exact False.elim (h p.1)
  | succ k => exact ⟨k, rfl, p.1, fun j hj => p.2 (j+1) (by omega)⟩

-- Racha impar de b, seguida de un par 2 módulo 4.
inductive Vertical : Nat → Prop
  | par {b : Nat} (r : b%4=2) : Vertical b
  | impar {b : Nat} (r : b%2=1) (s : Vertical (T b)) : Vertical b

def Seguro (n b : Nat) : Prop :=
  b ≠ Z n ∧ b ≠ W n ∧ b ≠ 2*Z n ∧ 2*b+1 ≠ Z n ∧ 2*b+1 ≠ W n

theorem vertical (r : Vertical b) (h : Seguro n b) (p : Primero n b k) :
    Primero n (2*b+1) (k+1) := by
  induction r generalizing k with
  | @par b e =>
    obtain ⟨j, rfl, q⟩ := despues h.1 p
    have t : T b ≠ Z n := by
      unfold T; have := h.2.2.1; split <;> omega
    obtain ⟨i, rfl, u⟩ := despues t q
    have g : T (2*b+1) = 3*b+2 := paso _ (by omega)
    have f : T (3*b+2) = (3*b+2)/2 := paso _ (by omega)
    have c : T ((3*b+2)/2) = T (T b) := by
      rw [paso (x:=b) (b/2) (by omega)]
      unfold T; split <;> split <;> omega
    apply antes h.2.2.2.1
    rw [g]
    apply antes (by unfold Seguro W Z at *; omega)
    rw [f]
    apply antes (by unfold Z; omega)
    rw [c]
    exact u
  | @impar b e _ ih =>
    obtain ⟨j, rfl, q⟩ := despues h.1 p
    have t : Seguro n (T b) := by
      unfold Seguro W Z at *
      unfold T
      split <;> omega
    apply antes h.2.2.2.1
    rw [show T (2*b+1) = 2*T b+1 by unfold T; split <;> split <;> omega]
    exact ih t q

-- Incluye los pasos ordinarios de las flechas hasta el destino y la vuelta por R.
inductive Ruta (n : Nat) : Nat → Nat → Int → Prop
  | fin (a : Nat) : Ruta n a a 0
  | pasoT {a : Nat} (h : a ≠ Z n) : Ruta n a (T a) 1
  | regreso {b : Nat} (h : b ≠ Z n) : Ruta n (T b) b (-1)
  | mitad {b : Nat} (r : Vertical b) (h : Seguro n b) : Ruta n (2*b+1) b 1
  | unir {a b c : Nat} {i j : Int} (r : Ruta n a b i) (s : Ruta n b c j) : Ruta n a c (i+j)

theorem sumarCostes {i : Int} (r : Ruta n a b i) (p : Primero n b k) :
    ∃ j, Primero n a j ∧ (j : Int) = k+i := by
  induction r generalizing k with
  | fin => exact ⟨k, p, by omega⟩
  | pasoT h => exact ⟨_, antes h p, by omega⟩
  | regreso h =>
    obtain ⟨l, e, s⟩ := despues h p
    exact ⟨l, s, by omega⟩
  | mitad r h => exact ⟨_, vertical r h p, by omega⟩
  | unir _ _ iz de =>
    obtain ⟨l, hl, e⟩ := de p
    obtain ⟨m, hm, f⟩ := iz hl
    exact ⟨m, hm, by omega⟩

theorem reloj {i : Int} (r : Ruta n a (Z n) i) :
    ∃ j, Primero n a j ∧ (j : Int) = i := by
  obtain ⟨j, p, e⟩ := sumarCostes (k:=0) r ⟨rfl, by omega⟩
  exact ⟨j, p, by omega⟩

theorem margen {kv ku iv iu minimo maximo : Nat}
    (v : iv+minimo ≤ kv)
    (u : ku ≤ iu+maximo)
    (h : kv+maximo ≤ ku+minimo) : iv ≤ iu := by omega

#print axioms vertical
#print axioms reloj
#print axioms margen
end RelojRelevo
