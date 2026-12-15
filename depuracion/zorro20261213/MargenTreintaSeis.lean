/- Tritonas. Separar los primeros subárboles limita la memoria del núcleo. -/
import MargenPeso
namespace Tritonas.Margen.Hasta36

set_option maxRecDepth 8000
set_option maxHeartbeats 100000000

def rama (i : Nat) := busca (2^24) 75 (2^24*3^(i+1)) 1 1 (36-(i+1))

theorem r0 : rama 0 = true := by decide +kernel
theorem r1 : rama 1 = true := by decide +kernel
theorem r2 : rama 2 = true := by decide +kernel
theorem r3 : rama 3 = true := by decide +kernel
theorem r4 : rama 4 = true := by decide +kernel
theorem r5 : rama 5 = true := by decide +kernel
theorem r6 : rama 6 = true := by decide +kernel
theorem resto : (List.range' 7 29).all rama = true := by decide +kernel

theorem treintaSeis : verifica (2^24) 36 75 = true := by
  change (List.range 36).all rama = true
  rw [show List.range 36=0::1::2::3::4::5::6::List.range' 7 29 by decide]
  simp only [List.all_cons,r0,r1,r2,r3,r4,r5,r6,resto,Bool.and_true]

#print axioms treintaSeis
end Tritonas.Margen.Hasta36
