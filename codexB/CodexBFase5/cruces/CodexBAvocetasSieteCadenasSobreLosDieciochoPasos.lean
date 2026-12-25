import CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres

/- Codex B · R2091 · Avocetas. Siete testigos a dieciocho pasos. Cuatro orígenes aparecen también a diecisiete. -/
namespace CodexBAvocetasSieteCadenasSobreLosDieciochoPasos
open CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres (Tres Enlace persiste Ventaja)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem origen83103 : Tres 18 83103 116731 27327 7 17 0 9 (2^18*3^18) (2^28*3^12) (2^37*3^5) := by
  unfold Tres Enlace
  decide +kernel

theorem origen149247 : Tres 18 149247 157231 110427 10 18 0 9 (2^18*3^18) (2^26*3^13) (2^35*3^7) := by
  unfold Tres Enlace
  decide +kernel

theorem origen192583 : Tres 18 192583 243739 109807 6 0 18 1 (2^39*3^18) (2^33*3^22) (2^16*3^32) := by
  unfold Tres Enlace
  decide +kernel

theorem origen200319 : Tres 18 200319 211035 175663 9 17 1 15 (2^18*3^18) (2^26*3^13) (2^40*3^4) := by
  unfold Tres Enlace
  decide +kernel

theorem origen324699 : Tres 18 324699 405415 74991 4 17 0 15 (2^18*3^21) (2^31*3^13) (2^46*3^2) := by
  unfold Tres Enlace
  decide +kernel

theorem origen406719 : Tres 18 406719 571303 267495 8 18 0 10 (2^18*3^18) (2^28*3^12) (2^38*3^5) := by
  unfold Tres Enlace
  decide +kernel

theorem origen471643 : Tres 18 471643 503655 424959 16 5 17 12 (2^32*3^18) (2^21*3^25) (2^16*3^28) := by
  unfold Tres Enlace
  decide +kernel

end CodexBAvocetasSieteCadenasSobreLosDieciochoPasos
#print axioms CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.origen83103
#print axioms CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.origen149247
#print axioms CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.origen192583
#print axioms CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.origen200319
#print axioms CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.origen324699
#print axioms CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.origen406719
#print axioms CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.origen471643
