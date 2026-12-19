import Visitas

namespace Tramos
open CollatzLocal.Descent.Record
set_option maxRecDepth 6000
set_option exponentiation.threshold 1500
set_option maxHeartbeats 8000000

theorem visita559 : Fraction 559 (999023020 / 1000000000) := by
  have f := certificado (n:=555) (k:=213) (d:=976980) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita559

theorem visita565 : Fraction 565 (999158130 / 1000000000) := by
  have f := certificado (n:=561) (k:=207) (d:=841870) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita565

theorem visita640 : Fraction 640 (999681670 / 1000000000) := by
  have f := certificado (n:=636) (k:=132) (d:=318330) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita640
end Tramos
