import UnSigno

/- Una derecha alcanzada por el vecino da la fecha exacta de su
   primera igualdad cuando el primer signo es 1. -/
namespace PrimerSignoVecino
open Salidas Reinicios UnSigno

theorem llega {i z : Nat} (a : primero z i) :
    iterar i (derecha z)=derecha (iterar i z) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    have r : z%3=2 := a.2 0 (by omega)
    have q : primero (T z) i := ⟨a.1, fun t ht => a.2 (t+1) (by omega)⟩
    rw [iterar,iterar,(desde_dos z r).2.1,ih q]

theorem fecha {j i x y : Nat} (a : iterar j y=derecha (iterar j x))
    (s : signo (iterar j x) i 1) :
    iterar (j+i+1) y=iterar (j+i+1) x ∧ ∀ k≤j+i, iterar k y≠iterar k x := by
  constructor
  · rw [Nat.add_assoc,sumar,sumar j,a]
    exact coincide s
  intro k t eq
  obtain ⟨m,e⟩:=Nat.exists_eq_add_of_le t
  have r : iterar (j+i) y=iterar (j+i) x := by rw [e,sumar,sumar k,eq]
  rw [sumar,sumar j,a,llega s.1] at r
  unfold derecha at r
  have h:=s.1.1
  omega

def origen (q : Nat) := 3276799+2^36*q
def otro (q : Nat) := 2764799+2^31*(27*q)

theorem fila (q : Nat) :
    let x:=origen q
    let y:=otro q
    0<y ∧ y<x ∧ 32*(y+1)=27*(x+1) ∧
      iterar 36 x=13467290+3^24*q ∧
      iterar 36 (x-1)=derecha (iterar 36 x) ∧
      iterar 31 y=derecha (iterar 36 x) := by
  have a : iterar 36 3276799=13467290 ∧ peso 36 3276799=24 := by decide +kernel
  have b : iterar 36 3276798=40401872 ∧ peso 36 3276798=25 := by decide +kernel
  have c : iterar 31 2764799=40401872 ∧ peso 31 2764799=22 := by decide +kernel
  dsimp only [origen,otro,derecha]
  rw [show 3276799+2^36*q-1=3276798+2^36*q by omega,
    (alzar 36 3276799 q).1,(alzar 36 3276798 q).1,(alzar 31 2764799 _).1,
    a.1,a.2,b.1,b.2,c.1,c.2]
  omega

theorem piloto {q i : Nat} (s : signo (iterar 36 (origen q)) i 1) :
    let x:=origen q
    iterar (36+i+1) (x-1)=iterar (36+i+1) x ∧
    (∀ k≤36+i, iterar k (x-1)≠iterar k x) ∧
    iterar (31+i+1) (otro q)=iterar (36+i+1) x := by
  have a:= (fila q).2.2.2.2
  obtain ⟨e,r⟩:=fecha a.1 s
  refine ⟨e,r,?_⟩
  rw [←e,Nat.add_assoc,Nat.add_assoc 36,sumar 31,sumar 36,a.1,a.2]

#print axioms llega
#print axioms fecha
#print axioms fila
#print axioms piloto
end PrimerSignoVecino
