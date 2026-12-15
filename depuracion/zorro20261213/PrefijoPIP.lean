/- Todo el prefijo par, impar, par en el padre 578671.
   El siguiente bit y su sucesor dan las dos fechas de descenso temprano. -/
import TodosLosIndices
namespace RamaImpar.Tardia
open Salidas Reinicios
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
attribute [local irreducible] iterar peso T

def prefijo (u : Nat) := 4707439+4718592*u

theorem soloCentro {h r : Nat}
    (b : limpia h r (h+5) 0 (peso h r+2) (iterar h r)=true)
    (u : Nat) {k : Nat} (l : k≤h) : ¬Directa (r+9*2^h*u) k := by
  intro v
  obtain ⟨m,j,c,a⟩ := directaOrigen (prolonga v l)
  rw [(alzarNueve _ _ _).2,(alzarNueve _ _ _).1] at a
  have := (leer b a).2.1
  omega

theorem veinte (u : Nat) : Primera (prefijo (2*u)) 20 := by
  constructor
  · have a : Directa 4707439 20 := by
      apply daDirecta
      refine ⟨2385833,0,by decide,by decide,?_⟩
      unfold Alcanza
      decide +kernel
    rw [show prefijo (2*u)=4707439+9*2^20*u by unfold prefijo; omega]
    exact subeF (by decide) a u
  · intro k l
    exact soloCentro (r:=4707439) (h:=19) (by decide +kernel) (2*u) (by omega)

theorem veintiuno (u : Nat) : Primera (prefijo (4*u+3)) 21 := by
  constructor
  · have a : Directa 18863215 21 := by
      apply daDirecta
      refine ⟨14340430,0,by decide,by decide,?_⟩
      unfold Alcanza
      decide +kernel
    rw [show prefijo (4*u+3)=18863215+9*2^21*u by unfold prefijo; omega]
    exact subeF (by decide) a u
  · intro k l
    rw [show prefijo (4*u+3)=9426031+9*2^20*(2*u+1) by unfold prefijo; omega]
    exact soloCentro (r:=9426031) (h:=20) (by decide +kernel) _ (by omega)

theorem calendario (u : Nat) : ∃ H, Primera (prefijo u) H ∧
    ((u%2=0 ∧ H=20) ∨ (u%4=3 ∧ H=21) ∨
     (u%4=1 ∧ ∃ s z, lado (u/4)=2^s*z ∧ z%2=1 ∧ H=23+s)) := by
  by_cases b : u%2=0
  · have e := veinte (u/2)
    rw [show 2*(u/2)=u by omega] at e
    exact ⟨20,e,Or.inl ⟨b,rfl⟩⟩
  by_cases c : u%4=3
  · have e := veintiuno (u/4)
    rw [show 4*(u/4)+3=u by omega] at e
    exact ⟨21,e,Or.inr (Or.inl ⟨c,rfl⟩)⟩
  obtain ⟨s,z,e,o,g⟩ := cadaIndice (u/4)
  rw [show origen (u/4)=prefijo u by unfold origen prefijo; omega] at g
  exact ⟨23+s,g,Or.inr (Or.inr ⟨by omega,s,z,e,o,rfl⟩)⟩

#print axioms veinte
#print axioms veintiuno
#print axioms calendario
end RamaImpar.Tardia
