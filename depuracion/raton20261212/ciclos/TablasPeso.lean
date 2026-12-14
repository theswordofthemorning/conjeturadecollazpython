/- Los índices son desplazamientos desde el extremo más próximo.
   El valor 128 representaría toda la cola 128..5264. -/
import PrecioParejas
namespace Camaleonas

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem tabla_parejas :
    candidatosPeso 43=[] ∧
    candidatosPeso 44=List.range' 13 17 ++ [32] ∧
    candidatosPeso 45=List.range' 10 28 ++ [39,40] ∧
    candidatosPeso 46=List.range' 8 41 ∧
    candidatosPeso 47=List.range' 7 48 ++ [56] ∧
    candidatosPeso 48=List.range' 7 56 ++ [65] ∧
    candidatosPeso 49=List.range' 6 62 ++ [69,70] ∧
    candidatosPeso 50=List.range' 6 70 ++ [78] := by
  decide +kernel

#check tabla_parejas
#print axioms tabla_parejas
end Camaleonas
