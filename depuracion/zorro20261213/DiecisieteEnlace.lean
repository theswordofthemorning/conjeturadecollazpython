/- Toda cadena interior con al menos nueve enlaces usa sólo diecisiete
   duraciones. Se supone una duración total de a lo sumo 400. -/
import CadenaEnlace
namespace DiecisieteEnlace
open CosteEnlace

def duraciones := [29,32,35,37,40,43,46,48,51,54,59,62,65,70,73,81,92]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem tabla : ∀ j ∈ List.range 401, 28≤j →
    (2*3^((7*j-31)/11)≤2^j) ∧
    (3^((7*j+4)/11)<2^j → j ∈ duraciones) ∧
    (36≤j → 3^((2*j-2)/3)≥2^j) := by decide +kernel

theorem poco {j r : Nat} (l : 28≤j) (u : j≤400) (t : 2^j<2*3^r) :
    7*j≤11*r+30 := by
  have e := (tabla j (List.mem_range.mpr (by omega)) l).1
  apply Nat.le_of_not_lt
  intro h
  have := Nat.pow_le_pow_right (show 0<3 by decide) (show r≤(7*j-31)/11 by omega)
  omega

theorem uno {j r : Nat} (l : 28≤j) (u : j≤400) (p : 3^r<2^j) :
    (7*j≤11*r+6 → j∈duraciones) ∧ (36≤j → 3*r+5≤2*j) := by
  obtain ⟨e,f⟩ := (tabla j (List.mem_range.mpr (by omega)) l).2
  constructor
  · intro h
    have := Nat.pow_le_pow_right (show 0<3 by decide) (show (7*j+4)/11≤r by omega)
    exact e (by omega)
  intro h
  have := f h
  apply Nat.le_of_not_lt
  intro z
  have := Nat.pow_le_pow_right (show 0<3 by decide) (show (2*j-2)/3≤r by omega)
  omega

inductive Suma : List Nat → Nat → Nat → Prop
  | fin : Suma [] 0 0
  | paso {j r J R : Nat} {L : List Nat} (l : 28≤j) (p : 3^r<2^j) (w : Suma L J R) :
      Suma (j::L) (j+J) (r+R)

theorem contar {L : List Nat} {J R : Nat} (s : Suma L J R) (u : J≤400) :
    28*L.length≤J ∧ 11*R+3*L.length≤7*J ∧
    (7*J≤11*R+3*L.length+3 → ∀ j ∈ L, j∈duraciones) ∧
    ((∀ j ∈ L, 36≤j) → 3*R+5*L.length≤2*J) := by
  induction s with
  | fin => simp
  | @paso j r J R L l p w ih =>
    obtain ⟨a,b,c,d⟩ := ih (by omega)
    have e := (coste l p).1
    obtain ⟨f,g⟩ := uno l (by omega) p
    simp only [List.length_cons,List.mem_cons]
    refine ⟨by omega,by omega,?_,?_⟩
    · rintro h i (rfl|v)
      · exact f (by omega)
      exact c (by omega) i v
    intro v
    have := g (v j (.inl rfl))
    have := d (fun i q => v i (.inr q))
    omega

theorem nueve {L : List Nat} {J R : Nat} (s : Suma L J R) (u : J≤400)
    (p : 2^J<2*3^R) (h : 9≤L.length) :
    (∀ j ∈ L, j∈duraciones) ∧ ∃ j ∈ L, j≤35 := by
  obtain ⟨a,b,c,d⟩ := contar s u
  have v := poco (by omega) u p
  refine ⟨c (by omega),?_⟩
  apply Classical.byContradiction
  intro z
  have := d (fun i q => Nat.lt_of_not_ge (fun w => z ⟨i,q,w⟩))
  omega

#print axioms tabla
#print axioms poco
#print axioms uno
#print axioms contar
#print axioms nueve
end DiecisieteEnlace
