import CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres

/- Codex B · R2090 · Avocetas. Cinco testigos del cruce a diecisiete pasos. Para cada uno, aplicar persiste a cualquier índice natural. -/
namespace CodexBAvocetasCincoCadenasSobreLosDiecisietePasos
open CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres (Tres Enlace persiste Ventaja)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem origen83103 : Tres 17 83103 116731 27327 7 17 0 9 (2^17*3^17) (2^27*3^11) (2^36*3^4) := by
  unfold Tres Enlace
  decide +kernel

theorem origen123631 : Tres 17 123631 137211 85659 1 17 4 16 (2^17*3^20) (2^33*3^10) (2^45*3^2) := by
  unfold Tres Enlace
  decide +kernel

theorem origen200319 : Tres 17 200319 211035 175663 9 17 1 15 (2^17*3^17) (2^25*3^12) (2^39*3^3) := by
  unfold Tres Enlace
  decide +kernel

theorem origen324699 : Tres 17 324699 405415 74991 4 17 0 15 (2^17*3^21) (2^30*3^13) (2^45*3^2) := by
  unfold Tres Enlace
  decide +kernel

theorem origen471643 : Tres 17 471643 503655 424959 16 5 17 12 (2^32*3^17) (2^21*3^24) (2^16*3^27) := by
  unfold Tres Enlace
  decide +kernel

end CodexBAvocetasCincoCadenasSobreLosDiecisietePasos
#print axioms CodexBAvocetasCincoCadenasSobreLosDiecisietePasos.origen83103
#print axioms CodexBAvocetasCincoCadenasSobreLosDiecisietePasos.origen123631
#print axioms CodexBAvocetasCincoCadenasSobreLosDiecisietePasos.origen200319
#print axioms CodexBAvocetasCincoCadenasSobreLosDiecisietePasos.origen324699
#print axioms CodexBAvocetasCincoCadenasSobreLosDiecisietePasos.origen471643
