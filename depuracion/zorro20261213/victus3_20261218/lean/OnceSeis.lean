import RedondeoSeis
import DesvioImpar

/-! Primer exceso que permite llegar al centro antes que la fórmula de seis. -/
namespace OnceSeis
open Salidas Reinicios FechaImpar IdentidadBase AdelantoImpar
open RelojSeis BandaImpar RachaInversa
set_option maxHeartbeats 1600000000
set_option maxRecDepth 8192

def x (k : Nat) := 3*Z k+2
def datos : Datos :=
  ⟨1076885558738335,3206175906594816,5601506796893237,3^34,39,21⟩

theorem bien : limites datos=true := by decide +kernel
theorem directa : probar ⟨243,99,99⟩ 64 39 1076885558738335 3206175906594816
    5601506796893237 (3^34) 0 1=true := by decide +kernel
theorem desvios : DesvioImpar.espera datos 24 2 3=true := by decide +kernel

end OnceSeis
#print axioms OnceSeis.directa
#print axioms OnceSeis.desvios
