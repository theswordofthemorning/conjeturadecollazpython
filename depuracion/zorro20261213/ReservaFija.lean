/- Cifras de una palabra de posiciones 0,...,n. El valor verdadero es 1.
   E j significa que la arista (j,j+1) admite un regreso bajo.
   La última posición puede ser un 1 auxiliar controlado por la reserva. -/
import TablaPatron
namespace Franjas.Reserva
open Patron
set_option maxHeartbeats 4000000

abbrev Bits := Nat → Prop

def Sube (n : Nat) (E x : Bits) :=
  ∃ j, j<n ∧ E j ∧ ¬x j ∧ x (j+1)

def Cadena (E : Bits) (l r : Nat) :=
  ∀ j, l≤j → j<r → E j

def Par (n : Nat) (E R : Bits) :=
  ∃ l r, l<r ∧ r≤n ∧ R l ∧ R r ∧ Cadena E l r

def Fija (n : Nat) (E R : Bits) :=
  ∃ f : Bits, f n ∧ ∀ x : Bits, (∀ j, R j → (x j ↔ f j)) → Sube n E x

def Adaptada (n : Nat) (E R : Bits) :=
  ∀ g : Bits, ∃ x : Bits, (∀ j, ¬R j → (x j ↔ g j)) ∧ Sube n E x

theorem sinSubida {n : Nat} {E x : Bits} (h : ¬Sube n E x) (l : Nat)
    (z : ¬x l) {r : Nat} (a : l≤r) (b : r≤n) (c : Cadena E l r) : ¬x r := by
  induction r with
  | zero =>
    have : l=0 := by omega
    exact this ▸ z
  | succ k ih =>
    by_cases d : l=k+1
    · exact d ▸ z
    have u := ih (by omega) (by omega) (fun j t v => c j t (by omega))
    intro w
    exact h ⟨k,by omega,c k (by omega) (by omega),u,w⟩

theorem fuerza {n : Nat} {E R : Bits} (p : Par n E R) : Fija n E R := by
  obtain ⟨l,r,a,b,u,v,c⟩ := p
  refine ⟨fun j => j≠l, by omega, ?_⟩
  intro x hx
  apply Classical.byContradiction
  intro h
  have z : ¬x l := fun t => (hx l u).mp t rfl
  exact sinSubida h l z (Nat.le_of_lt a) b c ((hx r v).mpr (by omega))

theorem adapta {n : Nat} {E R : Bits} (p : Fija n E R) : Adaptada n E R := by
  obtain ⟨f,_,h⟩ := p
  intro g
  refine ⟨fun j => (R j ∧ f j) ∨ (¬R j ∧ g j), ?_, h _ ?_⟩
  · intro j r
    simp [r]
  · intro j r
    simp [r]

-- Sin dos posiciones en una cadena, el exterior impide cualquier ascenso.
theorem necesario {n : Nat} {E R : Bits} (p : Adaptada n E R) : Par n E R := by
  let g := fun j => ∃ r, j<r ∧ r≤n ∧ R r ∧ Cadena E j r
  obtain ⟨x,h,j,b,t,u,v⟩ := p g
  have a : g j := by
    by_cases w : R (j+1)
    · exact ⟨j+1,by omega,b,w,fun k l r => (show k=j by omega) ▸ t⟩
    obtain ⟨r,s,q,f,c⟩ := (h (j+1) w).mp v
    refine ⟨r, by omega,q,f,?_⟩
    intro k l d
    by_cases e : k=j
    · exact e ▸ t
    exact c k (by omega) d
  have w : R j := Classical.byContradiction fun z => u ((h j z).mpr a)
  obtain ⟨r,s,q,f,c⟩ := a
  exact ⟨j,r,s,q,w,f,c⟩

theorem equivalencia (n : Nat) (E R : Bits) :
    (Adaptada n E R ↔ Fija n E R) ∧ (Fija n E R ↔ Par n E R) :=
  ⟨⟨fun a => fuerza (necesario a), adapta⟩, ⟨fun f => necesario (adapta f), fuerza⟩⟩

def umbral (a b c d : Nat) : Nat :=
  if a≤d then 0 else if b≤d then 1 else if c≤d then 2 else 3

def seis (v : Fila) (d : Nat) : Bool :=
  match v.extras with
  | [a,b,c,e,f,g] =>
    let A := umbral a b c d
    let B := umbral e f g d
    c≤b && b≤a && g≤f && f≤e &&
      ([(0,0),(1,0),(1,1),(2,1),(3,1),(3,2)] : List (Nat × Nat)).contains (A,B)
  | _ => false

set_option maxHeartbeats 12000000 in
theorem seisCasos : filas.all fun v => (List.range 66).all (seis v) := by decide +kernel

#print axioms equivalencia
#print axioms seisCasos
end Franjas.Reserva
