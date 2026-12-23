import CodexBEnsayoDeCorte

/- Codex B · El núcleo verifica la lista de pares para las
   cinco progresiones módulo 9, los cinco sufijos y el potencial. -/
namespace CodexBCertificadoDeCorte
open CodexBEnsayoDeCorte
set_option maxRecDepth 28000
set_option maxHeartbeats 400000000
set_option Elab.async false

theorem potencial : (List.range 2187).all localiza=true := by decide +kernel

theorem cinco : puerta 3455=true ∧ puerta 1215=true ∧ puerta 2719=true ∧
    puerta 1983=true ∧ puerta 1951=true := by decide +kernel

theorem clase0 : prefijo 16 0 9 9=true := by decide +kernel
theorem clase1 : prefijo 16 1 9 9=true := by decide +kernel
theorem clase3 : prefijo 16 3 9 9=true := by decide +kernel
theorem clase6 : prefijo 16 6 9 9=true := by decide +kernel
theorem clase7 : prefijo 16 7 9 9=true := by decide +kernel

end CodexBCertificadoDeCorte
#print axioms CodexBCertificadoDeCorte.potencial
#print axioms CodexBCertificadoDeCorte.cinco
#print axioms CodexBCertificadoDeCorte.clase0
#print axioms CodexBCertificadoDeCorte.clase1
#print axioms CodexBCertificadoDeCorte.clase3
#print axioms CodexBCertificadoDeCorte.clase6
#print axioms CodexBCertificadoDeCorte.clase7
