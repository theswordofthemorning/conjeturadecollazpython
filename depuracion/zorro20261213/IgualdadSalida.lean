/- La condición estricta es necesaria. El padre 91 admite una
   reunión directa con dos pares consecutivos en la salida. -/
import SumaSalida
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem igualdadTres :
    ∃ n q x : Nat, n%589824 ∈ QuinceMenos.pendientes ∧
      iterar 16 n+1=2^25*q ∧ q%2=1 ∧ x+1=3^25*q ∧
      peso 2 x=0 ∧ sumaSalida 2 x=3^(peso 2 x+1) ∧
      Directa n (16+25+2) := by
  refine ⟨24954998095963,2010303,1703306833429091228,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try decide +kernel
  apply daDirecta
  refine ⟨22484858437631,27,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · unfold Alcanza
    decide +kernel

#print axioms igualdadTres
end RamaImpar
