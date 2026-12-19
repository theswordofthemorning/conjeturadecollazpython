import CruceLetras
import CifrasFinas

namespace Letras
open Finset CollatzLocal Raices IgualdadIdentitaria
set_option maxRecDepth 40000
set_option exponentiation.threshold 2000
set_option maxHeartbeats 2400000

theorem cuenta547 : #(candidatos 528) =
    810046249584950625651195957565449552110203643158023228226627321630321603219763786131553177206690588901777265462800454030390762682634913269821999775018111 := by
  rw [leer]
  decide +kernel

theorem limite547 : #(candidatos 528) < 2^508 := by
  rw [cuenta547]
  decide +kernel

#print axioms cuenta547
#print axioms limite547

theorem altura547 : #(candidatos 528) < 2^508 ∧
    ∃ p, 999021760 / 1000000000 < p ∧ Ceiling.CommonDensity (Reunidos 528) p :=
  ⟨limite547, piso (n:=528) Capas.Energia.visita547⟩

theorem altura565 : #(candidatos 546) < 2^525 ∧
    ∃ p, 999429002 / 1000000000 < p ∧ Ceiling.CommonDensity (Reunidos 546) p :=
  ⟨limite565, piso (n:=546) Capas.Energia.visita565⟩

theorem altura640 : #(candidatos 621) < 2^596 ∧
    ∃ p, 999842924 / 1000000000 < p ∧ Ceiling.CommonDensity (Reunidos 621) p :=
  ⟨limite640, piso (n:=621) Capas.Energia.visita640⟩

theorem error_fino (F : ℕ → Prop) :
    0 ≤ ley F - parcial 528 F ∧ ley F - parcial 528 F < 978240 / 1000000000 := by
  refine ⟨(error _ _).1,(error _ _).2.trans_lt ?_⟩
  have hp := perdida (n:=528) Capas.Energia.visita547
  norm_num at hp ⊢
  exact hp

theorem transferir547 (h : Cierre 528) :
    ∃ p, 999021760 / 1000000000 < p ∧ Ceiling.CommonDensity LlegaA1 p :=
  condicional (n:=528) Capas.Energia.visita547 h

#print axioms altura547
#print axioms altura565
#print axioms altura640
#print axioms error_fino
#print axioms transferir547
end Letras
