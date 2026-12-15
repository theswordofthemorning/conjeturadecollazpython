import RamaSalida
import RamaLotes
namespace RamaImpar
open Salidas Reinicios
attribute [local irreducible] iterar peso T
set_option maxHeartbeats 1500000

theorem cerradaRatón {n s : Nat} (a : n%589824 ∈ QuinceMenos.pendientes)
    (b : 2^(2+s) ∣ iterar 16 n+1) :
    Cerrada n (18+s) (peso (18+s) n+2) (iterar (18+s) n) := by
  have v := List.all_eq_true.mp completas _ a
  exact familias v s (fun i hi => by rw [Salidas.sumar]; exact (racha _ _).mpr b i hi)

theorem limiteRatón {n s b B : Nat} (a : n%589824 ∈ QuinceMenos.pendientes)
    (r : 2^(2+s) ∣ iterar 16 n+1)
    (orden : ∀ t, b+B*t<n+9*2^(18+s)*t) (j : Nat) :
    (¬ ∀ t, iterar j (b+B*t) = iterar (18+s) (n+9*2^(18+s)*t)) ∧
    (¬ ∀ t, iterar j (b+B*t) = 3*iterar (18+s) (n+9*2^(18+s)*t)+2) := by
  have base := cerradaRatón a r
  exact ⟨sinCentro base orden j, sinDerecha base orden j⟩

#print axioms cerradaRatón
#print axioms limiteRatón
end RamaImpar
