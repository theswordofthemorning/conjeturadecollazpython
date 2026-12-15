/- Una visita anterior en toda una progresión de la clase 91. -/
import CorteExacto
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem borde34 :
    ∃ n q t a z : Nat, n%589824 ∈ QuinceMenos.pendientes ∧ 5≤n ∧
    iterar 16 n+1=2^34*q ∧ 3^25*q=288248217+2^29*t ∧
    2567997+3^14*t=2^a*z ∧ z%2=1 ∧
    Directa n 79 ∧ 79<16+34+29+a+2 := by
  refine ⟨4795352939260536429477979,754491924165267,1190737659599562147,
    3,711907664124657270655305,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try decide +kernel
  apply daDirecta
  refine ⟨3374969666961338171995519,4,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · unfold Alcanza
    decide +kernel

#print axioms borde34
end RamaImpar
