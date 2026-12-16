/- Inversión hasta el último reloj anterior a cada umbral. -/
import ArbolSalida
namespace TablaCuarto
open ArbolSalida

def raiz (s q c b : Nat) : Nodo :=
    ⟨c*q*3^s*81,c*q*3^s*21+b*2^s,2^s,0⟩

def pisoNueve (s q : Nat) : Nat :=
  if s=0 then (if q=1 then 13 else 21)
  else if s=1 then (if q=1 then 19 else 24)
  else if s=2 then 23 else max 25 (s+21)

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem dos : ∀ s ∈ List.range 20, ∀ q ∈ [1,3],
    buscar 1 0 0 (pisoNueve s q-6) (raiz s q 2 2)=[] := by decide +kernel
theorem tres : ∀ s ∈ List.range 20, ∀ q ∈ [1,3],
    buscar 1 0 0 (s+18) (raiz s q 3 5)=[] := by decide +kernel
theorem nueve : ∀ s ∈ List.range 20, ∀ q ∈ [1,3],
    buscar 1 0 0 (max 20 (s+18)) (raiz s q 9 11)=[] := by decide +kernel
theorem otra : buscar 1 0 0 9 ⟨54,14,1,0⟩=[] := by decide +kernel

#print axioms dos
#print axioms tres
#print axioms nueve
#print axioms otra
end TablaCuarto
