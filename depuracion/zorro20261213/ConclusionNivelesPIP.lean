/- Compilar después de las tablas FilasPIP y LadosPIP. -/
import LadosPIP
import CriterioNivelesPIP
namespace RamaImpar.PIP
open Salidas Reinicios
set_option maxRecDepth 60000

theorem todasLasFilas {b k t a q x : Nat} (f : (b,k) ∈ casos)
    (r : iterar 20 (b+9*2^20*t)+1=2^a*q) (y : x+1=3^a*q)
    (l : 93≤a) (pi : x%4=2) :
    Directa (b+9*2^20*t) (20+a+21) ↔ ∃ L, Reune b a q x 21 L :=
  veintiuno (List.all_eq_true.mp sinSegundo _ f) (List.all_eq_true.mp todosLados _ f) r y l pi

#print axioms todasLasFilas
end RamaImpar.PIP
