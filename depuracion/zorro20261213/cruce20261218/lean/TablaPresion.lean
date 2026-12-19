import PresionCuatro

/-! Certificado de todas las filas, con las tres extensiones de cada resto. -/
namespace Rapidez
open Ratón.Flexible
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem bloque (c : ℕ) (hc : c≤7) : Tramo (verifica c) 0 6561 := by
  apply comprueba
  interval_cases c <;> decide +kernel

#print axioms bloque
end Rapidez
