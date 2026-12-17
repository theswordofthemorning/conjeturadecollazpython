/- Una lista para todas las redes. El selector no cambia al ampliar. -/
import SumideroTerminal
namespace CadenaMarcas
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal RedHuellas
open ComponenteTerminal SumideroTerminal

inductive Lista (e : Nat → Nat) : Nat → List Nat → Prop where
  | fin : Lista e 1 []
  | paso {s n : Nat} {l : List Nat} : Fuente n s → Lista e (e (18*n+13)) l →
      Lista e s ((24*n+17)::l)

variable {L H x s : Nat} {e : Nat → Nat} {l : List Nat}

theorem completo (h : Lista e s l) :
    Hacia L H e 1 s ↔ ∀ c ∈ l, Usado L H c := by
  induction h with
  | fin => exact ⟨by simp,fun _ => .fin⟩
  | @paso s n l u _ ih =>
    have z : s≠1 := by have := (valor u).2; omega
    constructor
    · intro r
      generalize h : s=b at r
      cases r with
      | fin => exact (z h).elim
      | paso p q =>
        subst b
        obtain ⟨m,g,j,rfl⟩ := p
        rw [indice j u] at g q
        exact List.forall_mem_cons.mpr ⟨g,ih.mp q⟩
    intro r
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp r
    exact .paso ⟨n,a,u,rfl⟩ (ih.mpr b)

theorem enlaceUno (f : Selector e) (u : Admite L x) (h : Lista e (e x) l) :
    Red L H x 1 ↔ ∀ c ∈ l, Usado L H c := by
  have t : Terminal 1 := by intro b; unfold Baja; omega
  exact (reconoce f u (by decide) t (SumideroTerminal.uno e)).trans (completo h)

theorem sube {M K c : Nat} (u : L≤M) (v : H≤K) (a : Usado L H c) :
    Usado M K c := by
  obtain ⟨y,i,⟨j,d,p⟩,z,r⟩ := a
  exact ⟨y,i,⟨j,Nat.lt_of_lt_of_le d u,p⟩,Nat.le_trans z v,r⟩

theorem umbral {A B : Nat → Nat} {i : Nat} (f : Selector e)
    (u : Admite (A i) x) (h : Lista e (e x) l)
    (coste : Nat → Nat)
    (p : ∀ c ∈ l, Usado (A i) (B i) c ↔ coste c≤i) :
    Red (A i) (B i) x 1 ↔ ∀ c ∈ l, coste c≤i := by
  rw [enlaceUno f u h]
  exact ⟨fun q c b => (p c b).mp (q c b),fun q c b => (p c b).mpr (q c b)⟩

end CadenaMarcas
#print axioms CadenaMarcas.completo
#print axioms CadenaMarcas.enlaceUno
#print axioms CadenaMarcas.sube
#print axioms CadenaMarcas.umbral
