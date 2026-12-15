/- Gatas y Ratón. Si j puede exceder a i, sólo tres fechas
   iniciales necesitan un examen suplementario para J≤15. -/
import PrimerasVisitas
namespace Franjas.Capas
open Salidas Reinicios AlturaVecinas

def Libre (n k J : Nat) :=
  ∃ i≤k, ∃ j≤J, ∃ u, 0<u ∧ u<n ∧ iterar j u=iterar i n

def Temprana (n k J : Nat) :=
  ∃ i≤k, (i=0 ∨ (6<J ∧ (i=1 ∨ i=4))) ∧
    ∃ j≤J, ∃ u, 0<u ∧ u<n ∧ iterar j u=iterar i n

theorem recortar {n k J : Nat} (r : n%2097152=1989627) (hJ : J≤15) :
    Libre n k J ↔ Temprana n k J ∨ Visita n k J := by
  constructor
  · rintro ⟨i,a,j,b,u,c,d,e⟩
    induction i generalizing j with
    | zero => exact .inl ⟨0,a,.inl rfl,j,b,u,c,d,e⟩
    | succ i ih =>
      by_cases z : j≤i+1
      · exact .inr ⟨i+1,a,j,by omega,u,c,d,e⟩
      by_cases t : 6<J ∧ (i+1=1 ∨ i+1=4)
      · exact .inl ⟨i+1,a,.inr t,j,b,u,c,d,e⟩
      have g : J≤examinar i := by unfold examinar; split <;> omega
      cases j with
      | zero => omega
      | succ j =>
        rw [(ultimo i n).1] at e
        by_cases f : iterar j u%2=iterar i n%2
        · rw [(ultimo j u).1] at e
          have v := marcha (iterar j u)
          have w := marcha (iterar i n)
          rw [f,e] at v
          unfold Paso at v w
          exact ih (by omega) (j:=j) (by omega) (by omega)
        have x := inicial r (by omega) g (j+1) b u e
          (by intro v h; rw [show v=j by omega]; exact f)
        omega
  · rintro (⟨i,a,_,p⟩|⟨i,a,j,b,p⟩)
    · exact ⟨i,a,p⟩
    exact ⟨i,a,j,by omega,p⟩

theorem libreQuince {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hk : k≤h) : Libre n k 15 ↔ Temprana n k 15 ∨ Visita n k 5 := by
  rw [recortar (residuo hn l).2.1 (by decide), (primerasVisitas hn l hk).2]

theorem libreTres {n h k : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (hk : k≤h) : Libre n k 3 ↔ Temprana n k 3 ∨ Visita n k 1 := by
  rw [recortar (residuo hn l).2.1 (by decide), (primerasVisitas hn l hk).1]

#print axioms recortar
#print axioms libreQuince
#print axioms libreTres
end Franjas.Capas
