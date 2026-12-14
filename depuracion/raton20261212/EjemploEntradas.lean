/- Un par con desfase 38 que comparte exactamente los últimos 65 pasos. -/
import ParidadesEntrada

namespace Extensiones
open Salidas TresUnos

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem testigo_66 :
    iterar 421 (U 27)=47 ∧ iterar 459 (U 35)=142 ∧
    T 47=71 ∧ T 142=71 := by decide +kernel

theorem fin_desde_71 :
    iterar 65 71=1 ∧ ∀ j : Fin 65, iterar j.val 71≠1 := by decide +kernel

theorem primera_desde_71 {b k : ℕ} (he : iterar k (U b)=71) :
    Visita 1 b (k+65) := by
  constructor
  · rw [sumar,he,fin_desde_71.1]
  intro j hj hh
  by_cases hl : j≤k
  · have hg := he
    rw [←Nat.add_sub_of_le hl,sumar j,hh] at hg
    have := (PruebaM.uno (k-j)).1
    omega
  apply fin_desde_71.2 ⟨j-k,by omega⟩
  change iterar (j-k) 71=1
  rwa [←he,←sumar,show k+(j-k)=j by omega]

theorem ejemplo_entradas :
    Visita 1 27 487 ∧ Visita 1 35 525 ∧
    (∀ r, 0<r → r≤65 → iterar (487-r) (U 27)=iterar (525-r) (U 35)) ∧
    iterar (487-66) (U 27)%2≠iterar (525-66) (U 35)%2 := by
  obtain ⟨h1,h2,h3,h4⟩ := testigo_66
  have hx : iterar 422 (U 27)=71 := by rw [show 422=421+1 by decide,sumar 421 1,h1]; exact h3
  have hz : iterar 460 (U 35)=71 := by rw [show 460=459+1 by decide,sumar 459 1,h2]; exact h4
  refine ⟨primera_desde_71 hx,primera_desde_71 hz,?_,?_⟩
  · intro r _ hr
    rw [show 487-r=422+(65-r) by omega,show 525-r=460+(65-r) by omega,
      sumar 422,sumar 460,hx,hz]
  rw [show 487-66=421 by decide,show 525-66=459 by decide]
  rw [h1,h2]
  decide

end Extensiones

#print axioms Extensiones.testigo_66
#print axioms Extensiones.ejemplo_entradas
