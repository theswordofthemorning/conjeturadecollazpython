/- El menor candidato que supera el control de las huellas. Se distingue
   el cálculo de esas huellas de la igualdad en los dos prefijos. -/
import QuinceDoble
namespace TestigoQuince
open Salidas TresUnos InduccionTresClases InduccionVecinas

def indice := 12253269
def x := 9*indice+2
def y := 81*indice+20

theorem fecha : 2^23≤indice ∧ indice<2^24 ∧ plazo indice=27 ∧
    indice=30805+373*32768 ∧ iterar 15 x=198727103 ∧
    iterar 15 y=198727103 ∧ peso 15 x=10 ∧ peso 15 y=8 ∧
    iterar 14 x≠iterar 14 y := by decide +kernel

def Comprobacion :=
  Doble indice 27 ∧ ∀ a, 32≤a → a<373 →
    ¬Doble (30805+32768*a) (plazo (30805+32768*a))

theorem minimo (p : Comprobacion) {k : Nat} (g : 1048576≤k)
    (d : Doble k (plazo k)) (e : TreceDoble.Iguales 15 k) : indice≤k := by
  have l := QuinceDoble.unica g (Nat.le_refl _) d e
  have r := Nat.mod_add_div k 32768
  apply Nat.le_of_not_lt
  intro z
  unfold indice at z
  have f := p.2 (k/32768) (by omega) (by omega)
  rw [show 30805+32768*(k/32768)=k by omega] at f
  exact f d

theorem alcanza (p : Comprobacion) :
    Doble indice (plazo indice) ∧ TreceDoble.Iguales 15 indice := by
  obtain ⟨_,_,e,_,u,v,_⟩ := fecha
  rw [e]
  exact ⟨p.1,u.trans v.symm⟩

#print axioms fecha
#print axioms minimo
#print axioms alcanza
end TestigoQuince
