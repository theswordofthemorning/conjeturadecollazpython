/- Comprobaciones positivas de las dos marcas críticas. La exclusión en
   los cortes inferiores se contrasta mediante programas externos. -/
import EncuentroMarcas
namespace TestigosPersistencia
open Salidas Copa ComponenteTerminal TerminalesHuella InduccionImpares
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem primera : Usado (2^24) 26 444241385 := by
  have r : iterar 14 1109350829 = 444241385 := by decide +kernel
  exact ⟨1109350829,14,⟨13695689,by decide,.inr rfl⟩,by decide,by rw [r]; exact mismo _⟩

theorem ultima : Usado (2^41) 46 249463951176689 := by
  have r : iterar 12 155739116601083 = 249463951176689 := by decide +kernel
  exact ⟨155739116601083,12,⟨1922705143223,by decide,.inr rfl⟩,
    by decide,by rw [r]; exact mismo _⟩

theorem llegan :
    iterar 240 (origen 18039)=1 ∧ iterar 380 (origen 5849775)=1 := by
  decide +kernel

end TestigosPersistencia
#print axioms TestigosPersistencia.primera
#print axioms TestigosPersistencia.ultima
#print axioms TestigosPersistencia.llegan
