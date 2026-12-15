/- Generado por control_orden_directo.py. -/
import ReduceDirecto
namespace Tritonas.Pesos

def rutas : List Ruta := [
  ⟨11, 12944, 3, 4⟩,
  ⟨12, 42272, 3, 4⟩,
  ⟨6, 56, 1, 1⟩,
  ⟨7, 236, 2, 1⟩,
  ⟨7, 293, 2, 1⟩,
  ⟨8, 728, 2, 1⟩,
  ⟨8, 413, 3, 1⟩,
  ⟨8, 707, 3, 1⟩,
  ⟨9, 776, 2, 1⟩,
  ⟨9, 428, 3, 1⟩,
  ⟨9, 485, 3, 1⟩,
  ⟨9, 1244, 3, 1⟩,
  ⟨10, 1124, 3, 1⟩,
  ⟨10, 1541, 3, 1⟩,
  ⟨10, 1880, 3, 1⟩,
  ⟨10, 3020, 3, 1⟩,
  ⟨11, 200, 3, 1⟩,
  ⟨11, 3080, 3, 1⟩,
  ⟨11, 3992, 3, 1⟩,
  ⟨12, 3488, 2, 1⟩,
  ⟨12, 1160, 3, 1⟩,
  ⟨12, 5864, 3, 1⟩,
  ⟨13, 4448, 3, 1⟩,
  ⟨13, 10517, 3, 1⟩]

set_option maxHeartbeats 2000000
theorem controlRutas : rutas.all validaRuta = true := by decide +kernel

theorem reduce {a : Ruta} (h : a ∈ rutas) {k j g d : Nat} (n : Nat)
    (hg : 36≤g) (gt : g≤38)
    (p : Directo k (a.z+2^a.l*(3*(a.m*n))) j g d) :
    ∃ y, Cruzado k y (j-a.l) (g-(a.q+1)) d ∧ g-(a.q+1)≤36 ∧ j-a.l<j :=
  porRuta (List.all_eq_true.mp controlRutas _ h) n hg gt p

#print axioms controlRutas
#print axioms reduce
end Tritonas.Pesos
