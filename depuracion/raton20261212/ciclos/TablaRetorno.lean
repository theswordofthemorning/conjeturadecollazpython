/- Las dos comparaciones se hacen con el mismo coste, incluida la cola.
   La lista anterior para cien garantiza que basta llegar hasta 78. -/
import DuracionRetorno
import PisoPeso
namespace Camaleonas

def descartaRetorno (P h : ℕ) : Bool :=
  let coste := precioRetorno P h P+1000*maximoCola
  decide ((1185+2*h+1)*coste < 1000*2^65 ∧ (80+2*h+1)*coste < 1000*umbralLargo)

def candidatosRetorno (P : ℕ) :=
  ((List.range 78).map (fun i => i+1)).filter (fun h => !descartaRetorno P h)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem tabla_retorno :
    candidatosRetorno 46=[] ∧
    candidatosRetorno 47=List.range' 8 9 ∧
    candidatosRetorno 48=List.range' 8 12 ∧
    candidatosRetorno 49=List.range' 7 17 ∧
    candidatosRetorno 50=List.range' 6 21 := by
  decide +kernel

#check tabla_retorno
#print axioms tabla_retorno
end Camaleonas
