/- Primera obstrucción medida al plazo 24. Dos certificados enteros
   y dos contraejemplos al reducir en uno el exponente ternario. -/
import CertificarPrefijo

namespace VerificarPrefijo
open Salidas GrafoAnteriores RachaDerecha PasoTreintaCuatro

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem prueba24 : completo 1048579 (2^24*3^8) 24=true := by decide +kernel
theorem prueba33 : completo 1048579 (2^37*3^14) 33=true := by decide +kernel

theorem plazo (t : Nat) :
    let k := 1048579+2^37*3^14*t
    (∀ H, H<34 → Aislado k H ∧ ¬Conecta k H (9*k+2) (81*k+20) ∧
      ¬BajoEnRed k H (81*k+20)) ∧
    BajoEnRed k 34 (9*k+2) ∧ BajoEnRed k 34 (81*k+20) := by
  refine ⟨fun H h => falla prueba33 t (show H≤33 by omega),?_⟩
  simpa only [indice, Nat.mul_assoc] using cortes (3^14*t)

theorem borde24 :
    ∃ k l u, k=1048579+2^24*3^7*u ∧ l<k ∧ iterar 22 (81*l+20)=81*k+20 := by
  exact ⟨4769931329539,4182870943803,130,by decide,by decide,by decide +kernel⟩

theorem borde33 :
    ∃ k l u, k=1048579+2^37*3^13*u ∧ l<k ∧ iterar 33 (81*l+20)=81*k+20 := by
  exact ⟨575633716287124799491,472704494379613647867,2627,by decide,by decide,by decide +kernel⟩

#print axioms prueba24
#print axioms prueba33
#print axioms plazo
#print axioms borde24
#print axioms borde33
end VerificarPrefijo
