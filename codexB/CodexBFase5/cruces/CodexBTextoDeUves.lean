import CodexBCorteExacto

/- Codex B · Se marca cada enlace de 14 o 28 con los dos padres.
   La apertura de un enlace de 28 se decide leyendo sólo sus
   etiquetas y es válida simultáneamente para todas sus filas. -/
namespace CodexBTextoDeUves
open Salidas Reinicios CodexBArranque CodexBCorteCatorce
open CodexBDoceIntermedios (fila columna intermedio)
open CodexBDosExcepciones CodexBNudoCorto CodexBDosPorCatorce CodexBCuentaCatorce
attribute [local irreducible] T iterar peso QuinceMenos.pendientes pares
variable {r s m x y z a : ℕ}

inductive Pieza where
| una (r s : ℕ)
| dos (r s : ℕ)
deriving DecidableEq

open Pieza
variable {d : Pieza} {L K : List Pieza}

def enlace : Pieza → ℕ → ℕ → Prop
  | una r s => Cita r s 14
  | dos r s => Nudo r s

def paso : Pieza → ℕ
  | una _ _ => 1
  | dos _ _ => 2

def largo : List Pieza → ℕ
  | [] => 0
  | d::L => paso d+largo L

def lee : List Pieza → ℕ → ℕ → Prop
  | [],x,y => x=y
  | d::L,x,y => ∃ z, enlace d x z ∧ lee L z y

def salida (r : ℕ) :=
  if iterar 14 r%108=82 then 0 else if iterar 14 r%108=58 then 1
  else if iterar 14 r%108=10 then 3 else 7

def medio (r s : ℕ) := intermedio (salida r) (s%9)

theorem salida_de (f : fila a) (g : Envia r a) : salida r=a := by
  rw [salida,g.2]
  rcases f with rfl|rfl|rfl|rfl <;> decide

def abre : Pieza → List Pieza
  | una r s => [una r s]
  | dos r s => if emite r ∧ columna (s%9)
    then [una r (medio r s),una (medio r s) s] else [dos r s]

def lista (L : List Pieza) := L.flatMap abre

theorem concatena (L K : List Pieza) (x y : ℕ) :
    lee (L++K) x y ↔ ∃ z, lee L x z ∧ lee K z y := by
  induction L generalizing x with
  | nil => simp [lee]
  | cons d L ih =>
    simp only [List.cons_append,lee,ih]
    exact ⟨fun ⟨t,c,z,u,v⟩=>⟨z,⟨t,c,u⟩,v⟩,fun ⟨z,⟨t,c,u⟩,v⟩=>⟨t,c,z,u,v⟩⟩

theorem simple (d : Pieza) (x y : ℕ) : lee [d] x y ↔ enlace d x y := by
  simp only [lee,exists_eq_right]

theorem divide (d : Pieza) (x y : ℕ) : lee (abre d) x y ↔ enlace d x y := by
  cases d with
  | una r s => exact simple (una r s) x y
  | dos r s =>
    rw [abre];split
    · rename_i e
      obtain ⟨a,f,g⟩ := clase.mp e.1
      simp only [lee,enlace,exists_eq_right,medio,salida_de f g]
      constructor
      · rintro ⟨w,u,v⟩
        exact (inserta u.1.1 v.2.1.1 f e.2 g).mpr ⟨w,u,v⟩
      intro h
      exact (inserta h.1.1 h.2.1.1 f e.2 g).mp h
    exact simple _ _ _

theorem conserva (L : List Pieza) (x y : ℕ) : lee (lista L) x y ↔ lee L x y := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih =>
    change lee (abre d++lista L) x y ↔ _
    rw [concatena,lee]
    simp only [divide,ih]

end CodexBTextoDeUves
#print axioms CodexBTextoDeUves.salida_de
#print axioms CodexBTextoDeUves.divide
#print axioms CodexBTextoDeUves.conserva
