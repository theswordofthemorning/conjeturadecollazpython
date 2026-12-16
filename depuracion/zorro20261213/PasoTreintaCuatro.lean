/- La primera fila pendiente en h=20 a H=24 y una progresión que la contiene. -/
import AislarDerecha

namespace PasoTreintaCuatro
open Salidas TresUnos GrafoAnteriores FalloMenor

def indice (u : Nat) := 1048579+2^37*u
def anterior (u : Nat) := 567512+64*3^19*u

theorem orden (u : Nat) : anterior u<indice u := by
  unfold anterior indice; omega

theorem corteIzquierdo (u : Nat) :
    iterar 12 (9*indice u+2)=559874+3^5*(9*2^25*u) ∧
    12*(559874+3^5*(9*2^25*u)+1)≤9*indice u+2 := by
  unfold indice
  constructor
  · rw [show 9*(1048579+2^37*u)+2=9437213+2^12*(9*2^25*u) by omega,trasladar,
        show iterar 12 9437213=559874 by decide +kernel,
        show peso 12 9437213=5 by decide +kernel]
  · omega

theorem corteAnterior (u : Nat) :
    iterar 6 (9*anterior u+2)=718258+81*3^19*u ∧
    12*(718258+81*3^19*u+1)≤9*indice u+2 := by
  unfold anterior indice
  constructor
  · rw [show 9*(567512+64*3^19*u)+2=5107610+2^6*(9*3^19*u) by omega,trasladar,
        show iterar 6 5107610=718258 by decide +kernel,
        show peso 6 5107610=2 by decide +kernel]
    omega
  · omega

theorem encuentro (u : Nat) :
    iterar 34 (81*indice u+20)=iterar 3 (81*anterior u+20) := by
  unfold indice anterior
  rw [show 81*(1048579+2^37*u)+20=84934919+2^34*(648*u) by omega,
      show 81*(567512+64*3^19*u)+20=45968492+2^3*(648*3^19*u) by omega,
      trasladar,trasladar,show iterar 34 84934919=17238185 by decide +kernel,
      show iterar 3 45968492=17238185 by decide +kernel,
      show peso 34 84934919=20 by decide +kernel,show peso 3 45968492=1 by decide +kernel]
  omega

theorem cortes (u : Nat) :
    BajoEnRed (indice u) 34 (9*indice u+2) ∧ BajoEnRed (indice u) 34 (81*indice u+20) := by
  have f := orden u
  have g := Nat.le_of_lt f
  constructor
  · refine ⟨_,Conecta.tramo (Nat.le_refl _) (show 12≤34 by decide) (Or.inl rfl),?_⟩
    rw [(corteIzquierdo u).1]
    exact ⟨by omega,(corteIzquierdo u).2⟩
  · have z := Conecta.tramo (Nat.le_refl (indice u)) (show 34≤34 by decide) (Or.inr rfl)
    rw [encuentro] at z
    have b := (z.sumar (Conecta.tramo g (by decide) (Or.inr rfl)).invertir).sumar
      (Conecta.previo f).invertir
    refine ⟨_,b.sumar (Conecta.tramo g (show 6≤34 by decide) (Or.inl rfl)),?_⟩
    rw [(corteAnterior u).1]
    exact ⟨by omega,(corteAnterior u).2⟩

theorem resultado (u : Nat) (h : Antes (9*indice u+2)) : Bien (indice u) :=
  GrafoAnteriores.paso h (Or.inr (cortes u))

#print axioms orden
#print axioms corteIzquierdo
#print axioms corteAnterior
#print axioms encuentro
#print axioms cortes
#print axioms resultado
end PasoTreintaCuatro
