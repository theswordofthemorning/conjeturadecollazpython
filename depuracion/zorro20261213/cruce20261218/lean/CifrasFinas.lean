import TestFino

namespace Capas.Energia
open CollatzLocal.Descent.Record
set_option maxRecDepth 8000
set_option exponentiation.threshold 1500
set_option maxHeartbeats 24000000

theorem visita547 : Fraction 547 (999021760 / 1000000000) := by
  have f := certificado (n:=543) (k:=254) (d:=978240) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita547

theorem visita548 : Fraction 548 (999053156 / 1000000000) := by
  have f := certificado (n:=544) (k:=253) (d:=946844) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita548

theorem visita551 : Fraction 551 (999136251 / 1000000000) := by
  have f := certificado (n:=547) (k:=250) (d:=863749) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita551

theorem visita552 : Fraction 552 (999162900 / 1000000000) := by
  have f := certificado (n:=548) (k:=249) (d:=837100) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita552

theorem visita553 : Fraction 553 (999188625 / 1000000000) := by
  have f := certificado (n:=549) (k:=248) (d:=811375) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita553

theorem visita565 : Fraction 565 (999429002 / 1000000000) := by
  have f := certificado (n:=561) (k:=236) (d:=570998) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita565

theorem visita640 : Fraction 640 (999842924 / 1000000000) := by
  have f := certificado (n:=636) (k:=161) (d:=157076) (by decide) (by decide)
    (by decide) (by decide +kernel)
  norm_num at f ⊢
  exact f

#print axioms visita640
end Capas.Energia
