/- Las cuatro posiciones de los bloques quinto a octogésimo cuarto. -/
import CierreDesvio
namespace RamaImpar
set_option maxHeartbeats 900000000
set_option maxRecDepth 18000

theorem loteDesvios : (List.range 80).all (fun i => pruebaCuatro (4+i))=true := by
  decide +kernel

theorem cuatroHasta {E : Nat} (a : 4≤E) (l : E<84) : pruebaCuatro E=true := by
  have f := List.all_eq_true.mp loteDesvios (E-4) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le a] using f

#print axioms loteDesvios
#print axioms cuatroHasta
end RamaImpar
