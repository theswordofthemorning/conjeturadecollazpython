import SumaCapas

namespace Capas
open CollatzLocal.Descent.Record
set_option maxRecDepth 6000
set_option exponentiation.threshold 1500
set_option maxHeartbeats 16000000

theorem visita552 : Fraction 552 (999009490 / 1000000000) := by
  have f := certificado (n:=548) (k:=249) (d:=990510) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita552

theorem visita553 : Fraction 553 (999035214 / 1000000000) := by
  have f := certificado (n:=549) (k:=248) (d:=964786) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita553

theorem visita565 : Fraction 565 (999275591 / 1000000000) := by
  have f := certificado (n:=561) (k:=236) (d:=724409) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita565

theorem visita640 : Fraction 640 (999689513 / 1000000000) := by
  have f := certificado (n:=636) (k:=161) (d:=310487) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita640
end Capas
