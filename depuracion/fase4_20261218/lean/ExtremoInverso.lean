import CapaInversa

/- Una sola cota para todas las inicializaciones. La tabla incluye
   también pesos que no pueden ser los de un mínimo ajeno. -/
namespace AlturaInversa
open EnlacePar Letras CifrasVuelta

def limite : ℕ :=
  9446321818788618025011328098188176750168571089160500945317376086828972748908298031485461963448608052028263

def cotejar (w : ℕ) :=
  let v := primeros 52 (arranque w)
  decide (toma v ⟨w,false,false⟩ ≤ limite ∧ toma v ⟨w,true,false⟩ ≤ limite)

set_option maxRecDepth 120000
set_option maxHeartbeats 170000000
set_option exponentiation.threshold 800

theorem cotejo : (List.range 17).all cotejar = true ∧
    toma (primeros 52 2) ⟨16,false,false⟩ = limite := by decide +kernel

theorem comun (r : ℕ) :
    finales 373 (arranque (Reinicios.peso 16 r)) AlturaInversa.inicio (Letras.inicial r) ≤ limite := by
  have hw := Cota.tope 16 r
  rw [←valor_total (show (Letras.inicial r).w ≤ 16 from hw)]
  have a := List.all_eq_true.mp cotejo.1 (Reinicios.peso 16 r)
    (List.mem_range.mpr (by omega))
  simp only [cotejar,decide_eq_true_eq] at a
  unfold Letras.inicial
  cases marca (Cota.x0 r)
  · exact a.1
  · exact a.2

theorem margen : 1000000000000 * limite < 490992 * 2^373 := by decide +kernel
theorem medio : 2000000 * limite < 2^373 := by decide +kernel

#print axioms cotejo
#print axioms comun
#print axioms margen
#print axioms medio
end AlturaInversa
