import EnlacePar

/- La fila 0 olvida al vecino. La fila 1 exige igualdad y permite retirar la
   casilla. Las otras filas guardan ecuaciones q Y = p X + d. -/
namespace EnlacePar
open Salidas

def datos : List Dato := [
  ⟨1, 1, 0, 0, 0⟩,
  ⟨1, 1, 0, 1, 1⟩,
  ⟨1, 3, -2, 3, 2⟩,
  ⟨1, 3, -1, 1, 7⟩,
  ⟨3, 1, 2, 8, 4⟩,
  ⟨1, 1, 1, 4, 6⟩,
  ⟨1, 3, 1, 5, 10⟩,
  ⟨1, 9, -2, 12, 10⟩,
  ⟨3, 1, 1, 24, 1⟩,
  ⟨1, 3, 2, 6, 11⟩,
  ⟨1, 9, 1, 9, 23⟩,
  ⟨1, 3, 4, 9, 13⟩,
  ⟨1, 9, -1, 6, 54⟩,
  ⟨1, 3, 7, 14, 27⟩,
  ⟨1, 1, 4, 15, 17⟩,
  ⟨1, 1, 2, 5, 16⟩,
  ⟨1, 1, 3, 18, 11⟩,
  ⟨1, 1, 6, 16, 25⟩,
  ⟨3, 1, 5, 20, 15⟩,
  ⟨1, 9, 5, 11, 49⟩,
  ⟨9, 1, 8, 34, 20⟩,
  ⟨1, 1, -1, 22, 2⟩,
  ⟨3, 1, -1, 29, 21⟩,
  ⟨1, 27, 1, 19, 74⟩,
  ⟨9, 1, 2, 36, 29⟩,
  ⟨1, 1, 9, 28, 37⟩,
  ⟨3, 1, -2, 22, 30⟩,
  ⟨1, 9, 10, 19, 31⟩,
  ⟨3, 1, 14, 32, 38⟩,
  ⟨9, 1, -1, 73, 26⟩,
  ⟨3, 1, -4, 26, 42⟩,
  ⟨1, 9, 19, 33, 71⟩,
  ⟨3, 1, 7, 39, 16⟩,
  ⟨1, 3, 11, 17, 47⟩,
  ⟨9, 1, 4, 24, 24⟩,
  ⟨3, 1, 4, 4, 18⟩,
  ⟨9, 1, 1, 0, 22⟩,
  ⟨1, 3, 13, 40, 31⟩,
  ⟨3, 1, 20, 48, 53⟩,
  ⟨9, 1, 11, 91, 35⟩,
  ⟨1, 1, 7, 41, 59⟩,
  ⟨3, 1, 11, 58, 50⟩,
  ⟨3, 1, -7, 90, 44⟩,
  ⟨1, 9, 8, 52, 47⟩,
  ⟨1, 1, -4, 46, 61⟩,
  ⟨1, 3, 5, 16, 51⟩,
  ⟨1, 1, -2, 21, 57⟩,
  ⟨1, 9, 16, 43, 56⟩,
  ⟨3, 1, 10, 18, 28⟩,
  ⟨1, 27, 7, 43, 0⟩,
  ⟨1, 1, 5, 55, 13⟩,
  ⟨1, 9, 7, 45, 62⟩,
  ⟨1, 9, 4, 84, 27⟩,
  ⟨3, 1, 29, 68, 79⟩,
  ⟨1, 27, -2, 82, 62⟩,
  ⟨3, 1, 8, 35, 41⟩,
  ⟨1, 9, 28, 64, 86⟩,
  ⟨1, 1, -3, 30, 65⟩,
  ⟨9, 1, 17, 69, 32⟩,
  ⟨1, 3, 10, 45, 83⟩,
  ⟨1, 27, 14, 49, 70⟩,
  ⟨1, 1, -6, 57, 85⟩,
  ⟨1, 27, 10, 80, 71⟩,
  ⟨9, 1, -5, 0, 30⟩,
  ⟨1, 9, 14, 51, 67⟩,
  ⟨1, 3, -5, 46, 81⟩,
  ⟨1, 3, 8, 11, 37⟩,
  ⟨1, 9, 25, 77, 0⟩,
  ⟨9, 1, 44, 76, 0⟩,
  ⟨27, 1, 26, 0, 69⟩,
  ⟨1, 27, 34, 78, 0⟩,
  ⟨1, 27, 28, 60, 88⟩,
  ⟨1, 9, 23, 37, 70⟩,
  ⟨27, 1, -1, 0, 63⟩,
  ⟨1, 81, 1, 60, 0⟩,
  ⟨1, 9, 13, 66, 0⟩,
  ⟨9, 1, 22, 39, 0⟩,
  ⟨1, 3, 14, 13, 0⟩,
  ⟨1, 27, 17, 75, 0⟩,
  ⟨1, 1, 14, 40, 0⟩,
  ⟨1, 27, 5, 51, 0⟩,
  ⟨1, 9, -8, 0, 81⟩,
  ⟨1, 27, -1, 52, 0⟩,
  ⟨1, 3, 16, 66, 0⟩,
  ⟨1, 9, 2, 10, 51⟩,
  ⟨1, 1, -9, 0, 89⟩,
  ⟨1, 9, 46, 72, 0⟩,
  ⟨1, 9, 32, 47, 0⟩,
  ⟨1, 27, 55, 87, 0⟩,
  ⟨1, 3, -14, 0, 0⟩,
  ⟨9, 1, -10, 63, 0⟩,
  ⟨27, 1, 17, 0, 34⟩ ]

def fila (i : ℕ) : Dato := datos.getD i ⟨1,1,0,0,0⟩
def siguiente (i : ℕ) (b : Bool) := if b then (fila i).impar else (fila i).par

def revisa (i : ℕ) (b : Bool) : Bool :=
  let k := siguiente i b
  decide (k=0) || verifica (fila i) (fila k) b.toNat

def relacion (i x y : ℕ) := i=0 ∨ cumple (fila i) x y

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem tabla : (List.range datos.length).all (fun i =>
    revisa i false && revisa i true) = true := by decide +kernel

theorem visto (i : ℕ) (b : Bool) : revisa i b = true := by
  by_cases h : i < datos.length
  · have a := List.all_eq_true.mp tabla i (List.mem_range.mpr h)
    cases b
    · exact (Bool.and_eq_true _ _).mp a |>.1
    · exact (Bool.and_eq_true _ _).mp a |>.2
  · have a : fila i = ⟨1,1,0,0,0⟩ := by
      simp [fila,List.getD,List.getElem?_eq_none (by omega : datos.length ≤ i)]
    cases b <;> simp [revisa,siguiente,a]

theorem paso {i x y : ℕ} (h : relacion i x y) :
    relacion (siguiente i (Letras.bit x)) (T x) (T y) := by
  rcases h with rfl|e
  · left
    cases Letras.bit x <;> rfl
  · have v := visto i (Letras.bit x)
    simp only [revisa,Bool.or_eq_true,decide_eq_true_eq] at v
    exact v.imp_right (conserva e)

theorem iguales {x y : ℕ} (h : relacion 1 x y) : x=y := by
  have e : 1*(y:ℤ)=1*x+0 := h.resolve_left (by decide)
  omega

theorem primera {x y : ℕ} (h : x=3*y+2) : relacion 2 x y := by
  right
  change 3*(y:ℤ)=1*x+(-2)
  omega

#print axioms tabla
#print axioms paso
#print axioms iguales
#print axioms primera
end EnlacePar
