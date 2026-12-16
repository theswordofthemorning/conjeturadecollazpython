/- La comprobación finita se formula como hipótesis separada de la
   reducción. Ejemplo de siete tramos con el plazo de su franja. -/
import NueveEnlace
namespace SieteEnlace
open Salidas FranjaEnlace NueveEnlace DiecisieteEnlace

def Comprobacion := ∀ h k a e t c g L, 20≤h → h≤26 →
    Lista h k a e t c g L → (∀ i ∈ L, i∈duraciones) → L.length≤7

theorem ocho (p : Comprobacion) {h k a e t c g : Nat} {L : List Nat}
    (v : 20≤h) (r : Lista h k a e t c g L) (u : L.sum≤400) : L.length≤8 := by
  by_cases b : 9≤L.length
  · obtain ⟨l,q⟩ := reducir v r u b
    have := p h k a e t c g L v l r q
    omega
  omega

theorem desde_veintisiete {h k a e t c g : Nat} {L : List Nat} (v : 27≤h)
    (r : Lista h k a e t c g L) (u : L.sum≤400) : L.length≤8 := by
  by_cases b : 9≤L.length
  · have := (reducir (by omega) r u b).1
    omega
  omega

def x (k : Nat) := 9*k+2
def y (k : Nat) := 81*k+20
theorem izq (k : Nat) : Lado k (x k) 0 := Or.inl ⟨rfl,rfl⟩
theorem der (k : Nat) : Lado k (y k) 2 := Or.inr ⟨rfl,rfl⟩

def tiempos := [35,81,65,65,73,35,46]
theorem duracion : tiempos.length=7 ∧ tiempos.sum=400 ∧ ∀ i ∈ tiempos, i∈duraciones :=
  by decide +kernel

set_option maxRecDepth 5000 in
theorem siete : Lista 26 109863421 (x 109863421) 0 73014838 (x 73014838) 0 tiempos := by
  have p : Lista 26 73014838 (x 73014838) 0 73014838 (x 73014838) 0 [] :=
    .fin (izq _) (by decide) (by decide)
  have p6 := Lista.paso (i:=46) (der 74864258) (by decide) (by decide) (by decide +kernel) (by decide) p
  have p5 := Lista.paso (i:=35) (der 81970346) (by decide) (by decide) (by decide +kernel) (by decide) p6
  have p4 := Lista.paso (i:=73) (izq 87351171) (by decide) (by decide) (by decide +kernel) (by decide) p5
  have p3 := Lista.paso (i:=65) (izq 88358229) (by decide) (by decide) (by decide +kernel) (by decide) p4
  have p2 := Lista.paso (i:=65) (izq 89376887) (by decide) (by decide) (by decide +kernel) (by decide) p3
  have p1 := Lista.paso (i:=81) (izq 100339256) (by decide) (by decide) (by decide +kernel) (by decide) p2
  exact .paso (izq _) (by decide) (by decide) (by decide +kernel) (by decide) p1

#print axioms ocho
#print axioms desde_veintisiete
#print axioms duracion
#print axioms siete
end SieteEnlace
