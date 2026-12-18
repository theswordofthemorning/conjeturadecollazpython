import RachaInversa

/-! Las dos exclusiones válidas sin tope de longitud. -/
namespace DosSitiosSeis
open RachaInversa Salidas Reinicios FechaImpar IdentidadBase
set_option maxHeartbeats 550000000
set_option maxRecDepth 8192

def centro : Datos :=
  ⟨1076885558738335,3206175906594816,5601506796893237,3^34,34,18⟩

def izquierdo : Datos :=
  ⟨1076885558738335,3206175906594816,1867168932297745,3^33,32,18⟩

theorem datos : limites centro=true ∧ limites izquierdo=true := by decide +kernel
theorem principal : ramas centro 34 0 0=true := by decide +kernel
theorem otro : ramas izquierdo 34 0 0=true := by decide +kernel

end DosSitiosSeis
#print axioms DosSitiosSeis.principal
#print axioms DosSitiosSeis.otro
