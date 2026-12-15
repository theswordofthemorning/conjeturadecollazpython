/- Generado por control_intermedio_peso.py. -/
import SinIntercambio
namespace Tritonas.Pesos

def ejemplos : List Caso := [
  ⟨⟨205144686131636494,34,57,45,61,6269620543749268736,626331,319⟩, 26, 12, 9411969593516810593568⟩,
  ⟨⟨671221345255447014,34,48,38,53,13351369696083956,410011,282⟩, 55, 11, 37914276262958715536⟩,
  ⟨⟨1105712497913631220,34,57,45,61,6269620543749268736,626331,319⟩, 53, 11, 9428351279628050510480⟩,
  ⟨⟨1347016904728559848,34,57,47,57,199930633457659904,626331,319⟩, 19, 11, 212751710278325908112⟩]

set_option maxRecDepth 8000
set_option maxHeartbeats 50000000

theorem controlEjemplos : ejemplos.all validaCaso = true := by
  decide +kernel

theorem cuatro {e : Caso} (h : e ∈ ejemplos) (n : Nat) :
    let s := 3^(e.f.g+4)*n
    ∃ z y, Directo (e.f.k+s) z (e.l+(e.f.j+2*s)) (e.f.g+4) e.f.d ∧
      Cruzado (e.f.k+s) y (e.f.j+2*s) e.f.g e.f.d ∧ Tramo e.l z y ∧
      SinCambio (e.l+(e.f.j+2*s)) z :=
  familias (List.all_eq_true.mp controlEjemplos _ h) n

#print axioms controlEjemplos
#print axioms cuatro
end Tritonas.Pesos
